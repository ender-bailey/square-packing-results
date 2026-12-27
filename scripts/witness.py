"""Write a certificate as a Squares Project witness (Witness/v2, rational corners).

    python3 -I scripts/witness.py n1130/n1130.cert.json

writes n1130/n1130_witness.yaml.
"""
import json
import sys
from fractions import Fraction
from pathlib import Path

path = Path(sys.argv[1])
name = path.name.removesuffix(".cert.json")
cert = json.loads(path.read_text())
out = ["softschema:", "  contract: packing.squares:Witness/v2", "witness:", f"  id: W-{name}", f"  n: {cert['n']}",
       "  square_size: '1'", f"  side: '{cert['side']}'", "  representation: corners", "  scalar:",
       "    kind: rational", "  coordinates:", "    origin: lower-left", "    axes: x-right-y-up",
       "    angle_unit: not-applicable", "  squares:"]
for i, q in enumerate(cert["squares"]):
    x, y, t = (Fraction(q[k]) for k in "xyt")
    c, s = (1 - t * t) / (1 + t * t) / 2, t / (1 + t * t)
    out += [f"  - id: {i}", "    corners:"]
    for a, b in ((-1, -1), (1, -1), (1, 1), (-1, 1)):
        out += [f"    - - '{x + a * c - b * s}'", f"      - '{y + a * s + b * c}'"]
(path.parent / f"{name}_witness.yaml").write_text("\n".join(out) + "\n")
