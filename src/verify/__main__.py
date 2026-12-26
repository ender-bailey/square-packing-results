"""``python -m verify FILE...``: exit 0 if all pass, 1 if any fail, 2 if malformed."""

from __future__ import annotations

import argparse

from .certificate import CertificateError, load
from .geometry import check, round_up


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="verify", description="Exact packing checker")
    parser.add_argument("files", nargs="+")
    status = 0
    for path in parser.parse_args(argv).files:
        try:
            report = check(load(path))
        except CertificateError as error:
            print(f"MALFORMED  {path}: {error}")
            status = 2
            continue
        if report.ok:
            print(
                f"CERTIFIED  {path}: s({report.n}) <= {round_up(report.side)} "
                f"({report.pairs} pairs, exact; an upper bound, not a proof of optimality)"
            )
        else:
            print(f"REJECTED   {path}: " + "; ".join(report.failures[:10]))
            status = max(status, 1)
    return status


if __name__ == "__main__":
    raise SystemExit(main())
