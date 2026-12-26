"""Strict reader for packing certificates.

A certificate is a JSON object::

    {
      "format": "square-packing-certificate/1",
      "n": 1,
      "side": "1",
      "squares": [{"x": "1/2", "y": "1/2", "t": "0"}],
      "meta": {"credit": "free text, ignored by the checker"}
    }

``x`` and ``y`` are the centre of a unit square and ``t = tan(theta/2)`` its
rotation. Every number is a string holding an integer or a fraction ``p/q``.
Decimals and JSON numbers are refused, so nothing passes through a float.
"""

from __future__ import annotations

import json
import re
import sys
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any

FORMAT = "square-packing-certificate/1"
MAX_DIGITS = 50_000
_RATIONAL = re.compile(r"-?[0-9]+(?:/[0-9]+)?", re.ASCII)


class CertificateError(ValueError):
    """The file is not a well-formed certificate, so nothing was checked."""


@dataclass(frozen=True)
class Square:
    x: Fraction
    y: Fraction
    t: Fraction


@dataclass(frozen=True)
class Certificate:
    n: int
    side: Fraction
    squares: tuple[Square, ...]


def _rational(value: Any, where: str) -> Fraction:
    if not isinstance(value, str) or not _RATIONAL.fullmatch(value):
        raise CertificateError(f"{where}: expected a string like \"3\" or \"-7/5\"")
    if len(value) > MAX_DIGITS:
        raise CertificateError(f"{where}: number is too long")
    top, _, bottom = value.partition("/")
    denominator = int(bottom) if bottom else 1
    if denominator == 0:
        raise CertificateError(f"{where}: zero denominator")
    return Fraction(int(top), denominator)


def _unique_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result = dict(pairs)
    if len(result) != len(pairs):
        raise CertificateError("duplicate key in JSON object")
    return result


def parse(text: str) -> Certificate:
    # Python refuses to convert integers over 4300 digits by default. Some
    # published certificates are longer, so allow up to our own limit.
    if 0 < sys.get_int_max_str_digits() < MAX_DIGITS:
        sys.set_int_max_str_digits(MAX_DIGITS)
    try:
        data = json.loads(text, object_pairs_hook=_unique_keys)
    except CertificateError:
        raise
    except (ValueError, RecursionError) as error:
        raise CertificateError(f"not valid JSON: {error}") from error
    if not isinstance(data, dict):
        raise CertificateError("expected a JSON object")
    required = {"format", "n", "side", "squares"}
    if not required <= data.keys() <= required | {"meta"}:
        raise CertificateError(f"keys must be {sorted(required)} and optionally 'meta'")
    if data["format"] != FORMAT:
        raise CertificateError(f"format must be {FORMAT!r}")
    n, raw = data["n"], data["squares"]
    if type(n) is not int or n < 1:
        raise CertificateError("n must be a positive integer")
    if not isinstance(raw, list) or len(raw) != n:
        raise CertificateError("the number of squares does not equal n")
    squares = []
    for i, item in enumerate(raw):
        # Unknown keys are refused: a stray "size" must never be ignored.
        if not isinstance(item, dict) or item.keys() != {"x", "y", "t"}:
            raise CertificateError(f"square {i}: keys must be exactly x, y, t")
        squares.append(Square(*(_rational(item[k], f"square {i} {k}") for k in "xyt")))
    return Certificate(n, _rational(data["side"], "side"), tuple(squares))


def load(path: str | Path) -> Certificate:
    try:
        return parse(Path(path).read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError) as error:
        raise CertificateError(f"cannot read {path}: {error}") from error
