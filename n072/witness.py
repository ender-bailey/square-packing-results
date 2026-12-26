"""Write n072_witness.yaml, the certificate as a Squares Project witness (Witness/v2, rational corners).

    python3 -I witness.py
"""
import json
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).parent
cert = json.loads((HERE / "n072.cert.json").read_text())
out = ["softschema:", "  contract: packing.squares:Witness/v2", "witness:", "  id: W-n072", f"  n: {cert['n']}",
       "  square_size: '1'", f"  side: '{cert['side']}'", "  representation: corners", "  scalar:",
       "    kind: rational", "  coordinates:", "    origin: lower-left", "    axes: x-right-y-up",
       "    angle_unit: not-applicable", "  squares:"]
for i, q in enumerate(cert["squares"]):
    x, y, t = (Fraction(q[k]) for k in "xyt")
    c, s = (1 - t * t) / (1 + t * t) / 2, t / (1 + t * t)
    out += [f"  - id: {i}", "    corners:"]
    for a, b in ((-1, -1), (1, -1), (1, 1), (-1, 1)):
        out += [f"    - - '{x + a * c - b * s}'", f"      - '{y + a * s + b * c}'"]
(HERE / "n072_witness.yaml").write_text("\n".join(out) + "\n")
