import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Basic.Real.Basic

namespace Theory
variable {a b W : ℝ}

theorem width_bounds (h : W ^ 2 + 2 * W = 1) (h0 : 0 ≤ W) : 0.4142135 < W ∧ W < 0.4142136 := by
  constructor <;> nlinarith

theorem poly_h1 (h0 : 0 ≤ a) (h1 : a ≤ b) (h2 : b ≤ W) (hW : W ^ 2 + 2 * W = 1) :
    0 ≤ -a^2*b^2 - a^2 - a*b + a - b^2 + b := by
  obtain ⟨w1, w2⟩ := width_bounds hW (by linarith)
  have x1 := sub_nonneg.2 h1
  have x2 := sub_nonneg.2 h2
  have c0 : 0 ≤ (5*W + 12) * (a ^ 0 * (b - a) ^ 1 * (W - b) ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c1 : 0 ≤ (13*W + 31) * (a ^ 0 * (b - a) ^ 2 * (W - b) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c2 : 0 ≤ (11*W + 26) * (a ^ 0 * (b - a) ^ 3 * (W - b) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c3 : 0 ≤ (3*W + 7) * (a ^ 0 * (b - a) ^ 4 * (W - b) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c4 : 0 ≤ (10*W + 24) * (a ^ 1 * (b - a) ^ 0 * (W - b) ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c5 : 0 ≤ (39*W + 93) * (a ^ 1 * (b - a) ^ 1 * (W - b) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c6 : 0 ≤ (44*W + 104) * (a ^ 1 * (b - a) ^ 2 * (W - b) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c7 : 0 ≤ (15*W + 35) * (a ^ 1 * (b - a) ^ 3 * (W - b) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c8 : 0 ≤ (24*W + 57) * (a ^ 2 * (b - a) ^ 0 * (W - b) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c9 : 0 ≤ (51*W + 120) * (a ^ 2 * (b - a) ^ 1 * (W - b) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c10 : 0 ≤ (25*W + 57) * (a ^ 2 * (b - a) ^ 2 * (W - b) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c11 : 0 ≤ (18*W + 42) * (a ^ 3 * (b - a) ^ 0 * (W - b) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c12 : 0 ≤ (17*W + 37) * (a ^ 3 * (b - a) ^ 1 * (W - b) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c13 : 0 ≤ (4*W + 8) * (a ^ 4 * (b - a) ^ 0 * (W - b) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  linear_combination c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + (5*W^2*a + 5*W^2*b - 2*W*a^2 - 2*W*a*b + 2*W*a - 2*W*b^2 + 2*W*b - a^2 - a*b + a - b^2 + b) * hW

theorem poly_h2 (h0 : 0 ≤ b) (h1 : b ≤ a) (h2 : a ≤ W) (hW : W ^ 2 + 2 * W = 1) :
    0 ≤ -W*a^3*b^3 - W*a^3*b - W*a^2*b^2 - W*a^2 - W*a*b^3 - W*a*b - W*b^2 - W - a^3*b^3 + a^3*b^2 + a^3*b + a^3 + 2*a^2*b + 2*a*b^2 + b^3 - b^2 + b + 1 := by
  obtain ⟨w1, w2⟩ := width_bounds hW (by linarith)
  have x1 := sub_nonneg.2 h1
  have x2 := sub_nonneg.2 h2
  have c0 : 0 ≤ (41*W + 99) * (b ^ 0 * (a - b) ^ 0 * (W - a) ^ 6) :=
    mul_nonneg (by linarith) (by positivity)
  have c1 : 0 ≤ (246*W + 594) * (b ^ 0 * (a - b) ^ 1 * (W - a) ^ 5) :=
    mul_nonneg (by linarith) (by positivity)
  have c2 : 0 ≤ (610*W + 1473) * (b ^ 0 * (a - b) ^ 2 * (W - a) ^ 4) :=
    mul_nonneg (by linarith) (by positivity)
  have c3 : 0 ≤ (805*W + 1944) * (b ^ 0 * (a - b) ^ 3 * (W - a) ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c4 : 0 ≤ (600*W + 1449) * (b ^ 0 * (a - b) ^ 4 * (W - a) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c5 : 0 ≤ (241*W + 582) * (b ^ 0 * (a - b) ^ 5 * (W - a) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c6 : 0 ≤ (41*W + 99) * (b ^ 0 * (a - b) ^ 6 * (W - a) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c7 : 0 ≤ (275*W + 664) * (b ^ 1 * (a - b) ^ 0 * (W - a) ^ 5) :=
    mul_nonneg (by linarith) (by positivity)
  have c8 : 0 ≤ (1360*W + 3284) * (b ^ 1 * (a - b) ^ 1 * (W - a) ^ 4) :=
    mul_nonneg (by linarith) (by positivity)
  have c9 : 0 ≤ (2695*W + 6508) * (b ^ 1 * (a - b) ^ 2 * (W - a) ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c10 : 0 ≤ (2691*W + 6499) * (b ^ 1 * (a - b) ^ 3 * (W - a) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c11 : 0 ≤ (1362*W + 3290) * (b ^ 1 * (a - b) ^ 4 * (W - a) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c12 : 0 ≤ (281*W + 679) * (b ^ 1 * (a - b) ^ 5 * (W - a) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c13 : 0 ≤ (733*W + 1770) * (b ^ 2 * (a - b) ^ 0 * (W - a) ^ 4) :=
    mul_nonneg (by linarith) (by positivity)
  have c14 : 0 ≤ (2917*W + 7044) * (b ^ 2 * (a - b) ^ 1 * (W - a) ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c15 : 0 ≤ (4400*W + 10627) * (b ^ 2 * (a - b) ^ 2 * (W - a) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c16 : 0 ≤ (2999*W + 7246) * (b ^ 2 * (a - b) ^ 3 * (W - a) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c17 : 0 ≤ (783*W + 1893) * (b ^ 2 * (a - b) ^ 4 * (W - a) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c18 : 0 ≤ (1032*W + 2492) * (b ^ 3 * (a - b) ^ 0 * (W - a) ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c19 : 0 ≤ (3141*W + 7587) * (b ^ 3 * (a - b) ^ 1 * (W - a) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c20 : 0 ≤ (3248*W + 7850) * (b ^ 3 * (a - b) ^ 2 * (W - a) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c21 : 0 ≤ (1145*W + 2771) * (b ^ 3 * (a - b) ^ 3 * (W - a) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c22 : 0 ≤ (832*W + 2010) * (b ^ 4 * (a - b) ^ 0 * (W - a) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c23 : 0 ≤ (1742*W + 4212) * (b ^ 4 * (a - b) ^ 1 * (W - a) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c24 : 0 ≤ (932*W + 2260) * (b ^ 4 * (a - b) ^ 2 * (W - a) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c25 : 0 ≤ (372*W + 900) * (b ^ 5 * (a - b) ^ 0 * (W - a) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c26 : 0 ≤ (402*W + 978) * (b ^ 5 * (a - b) ^ 1 * (W - a) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c27 : 0 ≤ (72*W + 176) * (b ^ 6 * (a - b) ^ 0 * (W - a) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  linear_combination c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15 + c16 + c17 + c18 + c19 + c20 + c21 + c22 + c23 + c24 + c25 + c26 + c27 + (41*W^5 + 29*W^4*b + 17*W^4 - 5*W^3*a^2 - 5*W^3*a*b - 17*W^3*b^2 + 12*W^3*b + 7*W^3 + 5*W^2*a^3 + 10*W^2*a^2*b - 2*W^2*a^2 + 10*W^2*a*b^2 - 2*W^2*a*b + 5*W^2*b^3 - 7*W^2*b^2 + 5*W^2*b + 3*W^2 + W*a^3*b + 2*W*a^3 - W*a^2*b^2 + 4*W*a^2*b - W*a^2 - W*a*b^3 + 4*W*a*b^2 - W*a*b + 2*W*b^3 - 3*W*b^2 + 2*W*b + W + a^3*b^2 + a^3*b + a^3 + 2*a^2*b + 2*a*b^2 + b^3 - b^2 + b + 1) * hW

theorem poly_h4 (h0 : 0 ≤ b) (h1 : b ≤ a) (h2 : a ≤ W) (hW : W ^ 2 + 2 * W = 1) :
    0 ≤ -W*a^4*b^3 - W*a^4*b + W*a^3*b^4 - W*a^3 + W*a*b^4 - W*a + W*b^3 + W*b - a^4*b^4 - a^4*b^3 + 2*a^4 + a^3*b^4 - a^3*b^3 - a^3*b - a^3 + a^2*b^3 + a^2*b - a*b^4 + a*b^3 + a*b + a - b^4 - b := by
  obtain ⟨w1, w2⟩ := width_bounds hW (by linarith)
  have x1 := sub_nonneg.2 h1
  have x2 := sub_nonneg.2 h2
  have c0 : 0 ≤ (99*W + 239) * (b ^ 0 * (a - b) ^ 1 * (W - a) ^ 7) :=
    mul_nonneg (by linarith) (by positivity)
  have c1 : 0 ≤ (693*W + 1673) * (b ^ 0 * (a - b) ^ 2 * (W - a) ^ 6) :=
    mul_nonneg (by linarith) (by positivity)
  have c2 : 0 ≤ (2038*W + 4920) * (b ^ 0 * (a - b) ^ 3 * (W - a) ^ 5) :=
    mul_nonneg (by linarith) (by positivity)
  have c3 : 0 ≤ (3284*W + 7928) * (b ^ 0 * (a - b) ^ 4 * (W - a) ^ 4) :=
    mul_nonneg (by linarith) (by positivity)
  have c4 : 0 ≤ (3151*W + 7607) * (b ^ 0 * (a - b) ^ 5 * (W - a) ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c5 : 0 ≤ (1813*W + 4377) * (b ^ 0 * (a - b) ^ 6 * (W - a) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c6 : 0 ≤ (584*W + 1410) * (b ^ 0 * (a - b) ^ 7 * (W - a) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c7 : 0 ≤ (82*W + 198) * (b ^ 0 * (a - b) ^ 8 * (W - a) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c8 : 0 ≤ (763*W + 1842) * (b ^ 1 * (a - b) ^ 1 * (W - a) ^ 6) :=
    mul_nonneg (by linarith) (by positivity)
  have c9 : 0 ≤ (4484*W + 10825) * (b ^ 1 * (a - b) ^ 2 * (W - a) ^ 5) :=
    mul_nonneg (by linarith) (by positivity)
  have c10 : 0 ≤ (10854*W + 26203) * (b ^ 1 * (a - b) ^ 3 * (W - a) ^ 4) :=
    mul_nonneg (by linarith) (by positivity)
  have c11 : 0 ≤ (13930*W + 33629) * (b ^ 1 * (a - b) ^ 4 * (W - a) ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c12 : 0 ≤ (10061*W + 24289) * (b ^ 1 * (a - b) ^ 5 * (W - a) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c13 : 0 ≤ (3906*W + 9430) * (b ^ 1 * (a - b) ^ 6 * (W - a) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c14 : 0 ≤ (642*W + 1550) * (b ^ 1 * (a - b) ^ 7 * (W - a) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c15 : 0 ≤ (70*W + 169) * (b ^ 2 * (a - b) ^ 0 * (W - a) ^ 6) :=
    mul_nonneg (by linarith) (by positivity)
  have c16 : 0 ≤ (2854*W + 6890) * (b ^ 2 * (a - b) ^ 1 * (W - a) ^ 5) :=
    mul_nonneg (by linarith) (by positivity)
  have c17 : 0 ≤ (12858*W + 31041) * (b ^ 2 * (a - b) ^ 2 * (W - a) ^ 4) :=
    mul_nonneg (by linarith) (by positivity)
  have c18 : 0 ≤ (24210*W + 58446) * (b ^ 2 * (a - b) ^ 3 * (W - a) ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c19 : 0 ≤ (23110*W + 55790) * (b ^ 2 * (a - b) ^ 4 * (W - a) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c20 : 0 ≤ (11172*W + 26970) * (b ^ 2 * (a - b) ^ 5 * (W - a) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c21 : 0 ≤ (2198*W + 5306) * (b ^ 2 * (a - b) ^ 6 * (W - a) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c22 : 0 ≤ (420*W + 1014) * (b ^ 3 * (a - b) ^ 0 * (W - a) ^ 5) :=
    mul_nonneg (by linarith) (by positivity)
  have c23 : 0 ≤ (6362*W + 15359) * (b ^ 3 * (a - b) ^ 1 * (W - a) ^ 4) :=
    mul_nonneg (by linarith) (by positivity)
  have c24 : 0 ≤ (20733*W + 50052) * (b ^ 3 * (a - b) ^ 2 * (W - a) ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c25 : 0 ≤ (28295*W + 68305) * (b ^ 3 * (a - b) ^ 3 * (W - a) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c26 : 0 ≤ (17828*W + 43034) * (b ^ 3 * (a - b) ^ 4 * (W - a) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c27 : 0 ≤ (4324*W + 10436) * (b ^ 3 * (a - b) ^ 5 * (W - a) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c28 : 0 ≤ (1062*W + 2564) * (b ^ 4 * (a - b) ^ 0 * (W - a) ^ 4) :=
    mul_nonneg (by linarith) (by positivity)
  have c29 : 0 ≤ (8750*W + 21124) * (b ^ 4 * (a - b) ^ 1 * (W - a) ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c30 : 0 ≤ (19559*W + 47215) * (b ^ 4 * (a - b) ^ 2 * (W - a) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c31 : 0 ≤ (17216*W + 41552) * (b ^ 4 * (a - b) ^ 3 * (W - a) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c32 : 0 ≤ (5366*W + 12946) * (b ^ 4 * (a - b) ^ 4 * (W - a) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c33 : 0 ≤ (1448*W + 3496) * (b ^ 5 * (a - b) ^ 0 * (W - a) ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c34 : 0 ≤ (7246*W + 17492) * (b ^ 5 * (a - b) ^ 1 * (W - a) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c35 : 0 ≤ (10074*W + 24312) * (b ^ 5 * (a - b) ^ 2 * (W - a) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c36 : 0 ≤ (4306*W + 10382) * (b ^ 5 * (a - b) ^ 3 * (W - a) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c37 : 0 ≤ (1120*W + 2704) * (b ^ 6 * (a - b) ^ 0 * (W - a) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c38 : 0 ≤ (3300*W + 7964) * (b ^ 6 * (a - b) ^ 1 * (W - a) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c39 : 0 ≤ (2178*W + 5246) * (b ^ 6 * (a - b) ^ 2 * (W - a) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c40 : 0 ≤ (464*W + 1120) * (b ^ 7 * (a - b) ^ 0 * (W - a) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c41 : 0 ≤ (632*W + 1520) * (b ^ 7 * (a - b) ^ 1 * (W - a) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c42 : 0 ≤ (80*W + 192) * (b ^ 8 * (a - b) ^ 0 * (W - a) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  linear_combination c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15 + c16 + c17 + c18 + c19 + c20 + c21 + c22 + c23 + c24 + c25 + c26 + c27 + c28 + c29 + c30 + c31 + c32 + c33 + c34 + c35 + c36 + c37 + c38 + c39 + c40 + c41 + c42 + (99*W^6*a - 99*W^6*b + 70*W^5*a*b + 41*W^5*a - 41*W^5*b - 41*W^4*a^3 + 29*W^4*a^2*b + 29*W^4*a*b + 17*W^4*a + 12*W^4*b^3 - 17*W^4*b + 24*W^3*a^4 - 12*W^3*a^3*b - 17*W^3*a^3 + 12*W^3*a^2*b + 12*W^3*a*b^3 + 12*W^3*a*b + 7*W^3*a - 12*W^3*b^4 + 5*W^3*b^3 - 7*W^3*b - 2*W^2*a^4*b + 10*W^2*a^4 - 5*W^2*a^3*b - 7*W^2*a^3 + 5*W^2*a^2*b^3 + 5*W^2*a^2*b - 3*W^2*a*b^4 + 5*W^2*a*b^3 + 5*W^2*a*b + 3*W^2*a - 5*W^2*b^4 + 2*W^2*b^3 - 3*W^2*b - W*a^4*b + 4*W*a^4 - 2*W*a^3*b^3 - 2*W*a^3*b - 3*W*a^3 + 2*W*a^2*b^3 + 2*W*a^2*b - W*a*b^4 + 2*W*a*b^3 + 2*W*a*b + W*a - 2*W*b^4 + W*b^3 - W*b - a^4*b^3 + 2*a^4 + a^3*b^4 - a^3*b^3 - a^3*b - a^3 + a^2*b^3 + a^2*b - a*b^4 + a*b^3 + a*b + a - b^4 - b) * hW

theorem poly_h5 (ha : 0 ≤ a) (ha' : a ≤ W) (hb : 0 ≤ b) (hb' : b ≤ W) (hW : W ^ 2 + 2 * W = 1) :
    0 ≤ -W*a^2*b^2 - W*a^2 - W*b^2 - W + a^3*b^2 + a^3 - a^2*b^2 - a^2*b - b + 1 := by
  obtain ⟨w1, w2⟩ := width_bounds hW (by linarith)
  have x1 := sub_nonneg.2 ha'
  have x2 := sub_nonneg.2 hb'
  have c0 : 0 ≤ (17*W + 41) * (a ^ 0 * (W - a) ^ 3 * b ^ 0 * (W - b) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c1 : 0 ≤ (22*W + 53) * (a ^ 0 * (W - a) ^ 3 * b ^ 1 * (W - b) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c2 : 0 ≤ (3*W + 7) * (a ^ 0 * (W - a) ^ 3 * b ^ 2 * (W - b) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c3 : 0 ≤ (51*W + 123) * (a ^ 1 * (W - a) ^ 2 * b ^ 0 * (W - b) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c4 : 0 ≤ (66*W + 159) * (a ^ 1 * (W - a) ^ 2 * b ^ 1 * (W - b) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c5 : 0 ≤ (9*W + 21) * (a ^ 1 * (W - a) ^ 2 * b ^ 2 * (W - b) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c6 : 0 ≤ (49*W + 118) * (a ^ 2 * (W - a) ^ 1 * b ^ 0 * (W - b) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c7 : 0 ≤ (60*W + 144) * (a ^ 2 * (W - a) ^ 1 * b ^ 1 * (W - b) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c8 : 0 ≤ (4*W + 8) * (a ^ 2 * (W - a) ^ 1 * b ^ 2 * (W - b) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c9 : 0 ≤ (17*W + 41) * (a ^ 3 * (W - a) ^ 0 * b ^ 0 * (W - b) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c10 : 0 ≤ (20*W + 48) * (a ^ 3 * (W - a) ^ 0 * b ^ 1 * (W - b) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  linear_combination c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + (17*W^4 - 12*W^3*b + 7*W^3 - 2*W^2*a^2 - 2*W^2*b^2 - 5*W^2*b + 3*W^2 + 2*W*a^3 - 2*W*a^2*b - W*a^2 - W*b^2 - 2*W*b + W + a^3 - a^2*b^2 - a^2*b - b + 1) * hW

theorem poly_h7 (ha : 0 ≤ a) (ha' : a ≤ W) (hb : 0 ≤ b) (hb' : b ≤ W) (hW : W ^ 2 + 2 * W = 1) :
    0 ≤ W*a^3*b^4 - W*a^3 + W*a*b^4 - W*a - a^4*b^4 + a^4*b + 2*a^4 + a^3*b^4 + a^3*b^3 + a^3*b - a^3 - a^2*b^3 - a^2*b - a*b^4 - a*b^3 - a*b + a - b^4 + b^3 := by
  obtain ⟨w1, w2⟩ := width_bounds hW (by linarith)
  have x1 := sub_nonneg.2 ha'
  have x2 := sub_nonneg.2 hb'
  have c0 : 0 ≤ (29*W + 70) * (a ^ 0 * (W - a) ^ 4 * b ^ 3 * (W - b) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c1 : 0 ≤ (17*W + 41) * (a ^ 0 * (W - a) ^ 4 * b ^ 4 * (W - b) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c2 : 0 ≤ (99*W + 239) * (a ^ 1 * (W - a) ^ 3 * b ^ 0 * (W - b) ^ 4) :=
    mul_nonneg (by linarith) (by positivity)
  have c3 : 0 ≤ (326*W + 787) * (a ^ 1 * (W - a) ^ 3 * b ^ 1 * (W - b) ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c4 : 0 ≤ (384*W + 927) * (a ^ 1 * (W - a) ^ 3 * b ^ 2 * (W - b) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c5 : 0 ≤ (290*W + 700) * (a ^ 1 * (W - a) ^ 3 * b ^ 3 * (W - b) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c6 : 0 ≤ (82*W + 198) * (a ^ 1 * (W - a) ^ 3 * b ^ 4 * (W - b) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c7 : 0 ≤ (297*W + 717) * (a ^ 2 * (W - a) ^ 2 * b ^ 0 * (W - b) ^ 4) :=
    mul_nonneg (by linarith) (by positivity)
  have c8 : 0 ≤ (949*W + 2291) * (a ^ 2 * (W - a) ^ 2 * b ^ 1 * (W - b) ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c9 : 0 ≤ (1065*W + 2571) * (a ^ 2 * (W - a) ^ 2 * b ^ 2 * (W - b) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c10 : 0 ≤ (604*W + 1458) * (a ^ 2 * (W - a) ^ 2 * b ^ 3 * (W - b) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c11 : 0 ≤ (110*W + 266) * (a ^ 2 * (W - a) ^ 2 * b ^ 4 * (W - b) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c12 : 0 ≤ (256*W + 618) * (a ^ 3 * (W - a) ^ 1 * b ^ 0 * (W - b) ^ 4) :=
    mul_nonneg (by linarith) (by positivity)
  have c13 : 0 ≤ (768*W + 1854) * (a ^ 3 * (W - a) ^ 1 * b ^ 1 * (W - b) ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c14 : 0 ≤ (768*W + 1854) * (a ^ 3 * (W - a) ^ 1 * b ^ 2 * (W - b) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c15 : 0 ≤ (328*W + 792) * (a ^ 3 * (W - a) ^ 1 * b ^ 3 * (W - b) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c16 : 0 ≤ (16*W + 40) * (a ^ 3 * (W - a) ^ 1 * b ^ 4 * (W - b) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c17 : 0 ≤ (82*W + 198) * (a ^ 4 * (W - a) ^ 0 * b ^ 0 * (W - b) ^ 4) :=
    mul_nonneg (by linarith) (by positivity)
  have c18 : 0 ≤ (246*W + 594) * (a ^ 4 * (W - a) ^ 0 * b ^ 1 * (W - b) ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c19 : 0 ≤ (246*W + 594) * (a ^ 4 * (W - a) ^ 0 * b ^ 2 * (W - b) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c20 : 0 ≤ (96*W + 232) * (a ^ 4 * (W - a) ^ 0 * b ^ 3 * (W - b) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  linear_combination c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15 + c16 + c17 + c18 + c19 + c20 + (99*W^6*a - 70*W^5*a*b + 41*W^5*a - 41*W^4*a^3 - 29*W^4*a^2*b - 29*W^4*a*b + 17*W^4*a + 29*W^4*b^3 + 24*W^3*a^4 + 12*W^3*a^3*b - 17*W^3*a^3 - 12*W^3*a^2*b - 12*W^3*a*b^3 - 12*W^3*a*b + 7*W^3*a - 12*W^3*b^4 + 12*W^3*b^3 + 5*W^2*a^4*b + 10*W^2*a^4 + 5*W^2*a^3*b - 7*W^2*a^3 - 5*W^2*a^2*b^3 - 5*W^2*a^2*b - 3*W^2*a*b^4 - 5*W^2*a*b^3 - 5*W^2*a*b + 3*W^2*a - 5*W^2*b^4 + 5*W^2*b^3 + 2*W*a^4*b + 4*W*a^4 + 2*W*a^3*b^3 + 2*W*a^3*b - 3*W*a^3 - 2*W*a^2*b^3 - 2*W*a^2*b - W*a*b^4 - 2*W*a*b^3 - 2*W*a*b + W*a - 2*W*b^4 + 2*W*b^3 + a^4*b + 2*a^4 + a^3*b^4 + a^3*b^3 + a^3*b - a^3 - a^2*b^3 - a^2*b - a*b^4 - a*b^3 - a*b + a - b^4 + b^3) * hW

theorem poly_va1 (h0 : 0 ≤ a) (h1 : a ≤ b) (h2 : b ≤ W) (hW : W ^ 2 + 2 * W = 1) :
    0 ≤ -W*a^6*b^2 - W*a^6 - 3*W*a^4*b^2 - 3*W*a^4 - 3*W*a^2*b^2 - 3*W*a^2 - W*b^2 - W - a^6*b^2 + a^6*b + 5*a^5*b^2 + 9*a^5 - 2*a^4*b^2 - a^4*b - 3*a^4 + 2*a^3*b^2 + 2*a^3 + 3*a^2*b^2 - a^2*b + 2*a^2 + a*b^2 - 3*a + b + 1 := by
  obtain ⟨w1, w2⟩ := width_bounds hW (by linarith)
  have x1 := sub_nonneg.2 h1
  have x2 := sub_nonneg.2 h2
  have c0 : 0 ≤ (239*W + 577) * (a ^ 0 * (b - a) ^ 0 * (W - b) ^ 8) :=
    mul_nonneg (by linarith) (by positivity)
  have c1 : 0 ≤ (2081*W + 5024) * (a ^ 0 * (b - a) ^ 1 * (W - b) ^ 7) :=
    mul_nonneg (by linarith) (by positivity)
  have c2 : 0 ≤ (7846*W + 18942) * (a ^ 0 * (b - a) ^ 2 * (W - b) ^ 6) :=
    mul_nonneg (by linarith) (by positivity)
  have c3 : 0 ≤ (16759*W + 40460) * (a ^ 0 * (b - a) ^ 3 * (W - b) ^ 5) :=
    mul_nonneg (by linarith) (by positivity)
  have c4 : 0 ≤ (22210*W + 53620) * (a ^ 0 * (b - a) ^ 4 * (W - b) ^ 4) :=
    mul_nonneg (by linarith) (by positivity)
  have c5 : 0 ≤ (18719*W + 45192) * (a ^ 0 * (b - a) ^ 5 * (W - b) ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c6 : 0 ≤ (9806*W + 23674) * (a ^ 0 * (b - a) ^ 6 * (W - b) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c7 : 0 ≤ (2921*W + 7052) * (a ^ 0 * (b - a) ^ 7 * (W - b) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c8 : 0 ≤ (379*W + 915) * (a ^ 0 * (b - a) ^ 8 * (W - b) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c9 : 0 ≤ (1574*W + 3800) * (a ^ 1 * (b - a) ^ 0 * (W - b) ^ 7) :=
    mul_nonneg (by linarith) (by positivity)
  have c10 : 0 ≤ (12143*W + 29316) * (a ^ 1 * (b - a) ^ 1 * (W - b) ^ 6) :=
    mul_nonneg (by linarith) (by positivity)
  have c11 : 0 ≤ (39659*W + 95746) * (a ^ 1 * (b - a) ^ 2 * (W - b) ^ 5) :=
    mul_nonneg (by linarith) (by positivity)
  have c12 : 0 ≤ (71240*W + 171990) * (a ^ 1 * (b - a) ^ 3 * (W - b) ^ 4) :=
    mul_nonneg (by linarith) (by positivity)
  have c13 : 0 ≤ (76140*W + 183820) * (a ^ 1 * (b - a) ^ 4 * (W - b) ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c14 : 0 ≤ (48479*W + 117040) * (a ^ 1 * (b - a) ^ 5 * (W - b) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c15 : 0 ≤ (17043*W + 41146) * (a ^ 1 * (b - a) ^ 6 * (W - b) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c16 : 0 ≤ (2554*W + 6166) * (a ^ 1 * (b - a) ^ 7 * (W - b) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c17 : 0 ≤ (4350*W + 10502) * (a ^ 2 * (b - a) ^ 0 * (W - b) ^ 6) :=
    mul_nonneg (by linarith) (by positivity)
  have c18 : 0 ≤ (29330*W + 70810) * (a ^ 2 * (b - a) ^ 1 * (W - b) ^ 5) :=
    mul_nonneg (by linarith) (by positivity)
  have c19 : 0 ≤ (81131*W + 195871) * (a ^ 2 * (b - a) ^ 2 * (W - b) ^ 4) :=
    mul_nonneg (by linarith) (by positivity)
  have c20 : 0 ≤ (118224*W + 285424) * (a ^ 2 * (b - a) ^ 3 * (W - b) ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c21 : 0 ≤ (95936*W + 231616) * (a ^ 2 * (b - a) ^ 4 * (W - b) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c22 : 0 ≤ (41174*W + 99406) * (a ^ 2 * (b - a) ^ 5 * (W - b) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c23 : 0 ≤ (7311*W + 17651) * (a ^ 2 * (b - a) ^ 6 * (W - b) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c24 : 0 ≤ (6488*W + 15664) * (a ^ 3 * (b - a) ^ 0 * (W - b) ^ 5) :=
    mul_nonneg (by linarith) (by positivity)
  have c25 : 0 ≤ (37672*W + 90952) * (a ^ 3 * (b - a) ^ 1 * (W - b) ^ 4) :=
    mul_nonneg (by linarith) (by positivity)
  have c26 : 0 ≤ (85612*W + 206696) * (a ^ 3 * (b - a) ^ 2 * (W - b) ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c27 : 0 ≤ (95684*W + 231016) * (a ^ 3 * (b - a) ^ 3 * (W - b) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c28 : 0 ≤ (52780*W + 127432) * (a ^ 3 * (b - a) ^ 4 * (W - b) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c29 : 0 ≤ (11524*W + 27824) * (a ^ 3 * (b - a) ^ 5 * (W - b) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c30 : 0 ≤ (5520*W + 13328) * (a ^ 4 * (b - a) ^ 0 * (W - b) ^ 4) :=
    mul_nonneg (by linarith) (by positivity)
  have c31 : 0 ≤ (27308*W + 65936) * (a ^ 4 * (b - a) ^ 1 * (W - b) ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c32 : 0 ≤ (48808*W + 117852) * (a ^ 4 * (b - a) ^ 2 * (W - b) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c33 : 0 ≤ (37772*W + 91208) * (a ^ 4 * (b - a) ^ 3 * (W - b) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c34 : 0 ≤ (10752*W + 25964) * (a ^ 4 * (b - a) ^ 4 * (W - b) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c35 : 0 ≤ (2544*W + 6144) * (a ^ 5 * (b - a) ^ 0 * (W - b) ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c36 : 0 ≤ (10884*W + 26288) * (a ^ 5 * (b - a) ^ 1 * (W - b) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c37 : 0 ≤ (14212*W + 34328) * (a ^ 5 * (b - a) ^ 2 * (W - b) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c38 : 0 ≤ (5872*W + 14184) * (a ^ 5 * (b - a) ^ 3 * (W - b) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c39 : 0 ≤ (496*W + 1200) * (a ^ 6 * (b - a) ^ 0 * (W - b) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c40 : 0 ≤ (2168*W + 5240) * (a ^ 6 * (b - a) ^ 1 * (W - b) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c41 : 0 ≤ (1700*W + 4108) * (a ^ 6 * (b - a) ^ 2 * (W - b) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c42 : 0 ≤ (192*W + 464) * (a ^ 7 * (b - a) ^ 1 * (W - b) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  linear_combination c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15 + c16 + c17 + c18 + c19 + c20 + c21 + c22 + c23 + c24 + c25 + c26 + c27 + c28 + c29 + c30 + c31 + c32 + c33 + c34 + c35 + c36 + c37 + c38 + c39 + c40 + c41 + c42 + (239*W^7 - 507*W^6*a + 169*W^6*b + 99*W^6 + 53*W^5*a^2 - 210*W^5*a - 29*W^5*b^2 + 70*W^5*b + 41*W^5 + 58*W^4*a^3 - 29*W^4*a^2*b + 22*W^4*a^2 + 29*W^4*a*b^2 - 87*W^4*a - 12*W^4*b^2 + 29*W^4*b + 17*W^4 - 51*W^3*a^4 + 24*W^3*a^3 + 21*W^3*a^2*b^2 - 12*W^3*a^2*b + 9*W^3*a^2 + 12*W^3*a*b^2 - 36*W^3*a - 5*W^3*b^2 + 12*W^3*b + 7*W^3 + 45*W^2*a^5 - 5*W^2*a^4*b - 21*W^2*a^4 + 10*W^2*a^3*b^2 + 10*W^2*a^3 + 9*W^2*a^2*b^2 - 5*W^2*a^2*b + 4*W^2*a^2 + 5*W^2*a*b^2 - 15*W^2*a - 2*W^2*b^2 + 5*W^2*b + 3*W^2 - W*a^6 + 18*W*a^5 - 7*W*a^4*b^2 - 2*W*a^4*b - 9*W*a^4 + 4*W*a^3*b^2 + 4*W*a^3 + 3*W*a^2*b^2 - 2*W*a^2*b + W*a^2 + 2*W*a*b^2 - 6*W*a - W*b^2 + 2*W*b + W + a^6*b + 5*a^5*b^2 + 9*a^5 - 2*a^4*b^2 - a^4*b - 3*a^4 + 2*a^3*b^2 + 2*a^3 + 3*a^2*b^2 - a^2*b + 2*a^2 + a*b^2 - 3*a + b + 1) * hW

theorem poly_va2 (h0 : 0 ≤ b) (h1 : b ≤ a) (h2 : a ≤ W) (hW : W ^ 2 + 2 * W = 1) :
    0 ≤ -W*a^6*b^2 - W*a^6 - 3*W*a^4*b^2 - 3*W*a^4 - 3*W*a^2*b^2 - 3*W*a^2 - W*b^2 - W - a^6*b^2 - a^6*b + 7*a^5*b^2 + 7*a^5 - 2*a^4*b^2 + a^4*b - 3*a^4 + 2*a^3*b^2 + 2*a^3 + 3*a^2*b^2 + a^2*b + 2*a^2 - a*b^2 - a - b + 1 := by
  obtain ⟨w1, w2⟩ := width_bounds hW (by linarith)
  have x1 := sub_nonneg.2 h1
  have x2 := sub_nonneg.2 h2
  have c0 : 0 ≤ (239*W + 577) * (b ^ 0 * (a - b) ^ 0 * (W - a) ^ 8) :=
    mul_nonneg (by linarith) (by positivity)
  have c1 : 0 ≤ (1743*W + 4208) * (b ^ 0 * (a - b) ^ 1 * (W - a) ^ 7) :=
    mul_nonneg (by linarith) (by positivity)
  have c2 : 0 ≤ (5562*W + 13428) * (b ^ 0 * (a - b) ^ 2 * (W - a) ^ 6) :=
    mul_nonneg (by linarith) (by positivity)
  have c3 : 0 ≤ (10211*W + 24652) * (b ^ 0 * (a - b) ^ 3 * (W - a) ^ 5) :=
    mul_nonneg (by linarith) (by positivity)
  have c4 : 0 ≤ (11849*W + 28607) * (b ^ 0 * (a - b) ^ 4 * (W - a) ^ 4) :=
    mul_nonneg (by linarith) (by positivity)
  have c5 : 0 ≤ (8940*W + 21584) * (b ^ 0 * (a - b) ^ 5 * (W - a) ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c6 : 0 ≤ (4316*W + 10420) * (b ^ 0 * (a - b) ^ 6 * (W - a) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c7 : 0 ≤ (1236*W + 2984) * (b ^ 0 * (a - b) ^ 7 * (W - a) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c8 : 0 ≤ (164*W + 396) * (b ^ 0 * (a - b) ^ 8 * (W - a) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c9 : 0 ≤ (1574*W + 3800) * (b ^ 1 * (a - b) ^ 0 * (W - a) ^ 7) :=
    mul_nonneg (by linarith) (by positivity)
  have c10 : 0 ≤ (9941*W + 24000) * (b ^ 1 * (a - b) ^ 1 * (W - a) ^ 6) :=
    mul_nonneg (by linarith) (by positivity)
  have c11 : 0 ≤ (27113*W + 65458) * (b ^ 1 * (a - b) ^ 2 * (W - a) ^ 5) :=
    mul_nonneg (by linarith) (by positivity)
  have c12 : 0 ≤ (41626*W + 100498) * (b ^ 1 * (a - b) ^ 3 * (W - a) ^ 4) :=
    mul_nonneg (by linarith) (by positivity)
  have c13 : 0 ≤ (39080*W + 94352) * (b ^ 1 * (a - b) ^ 4 * (W - a) ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c14 : 0 ≤ (22652*W + 54688) * (b ^ 1 * (a - b) ^ 5 * (W - a) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c15 : 0 ≤ (7628*W + 18416) * (b ^ 1 * (a - b) ^ 6 * (W - a) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c16 : 0 ≤ (1176*W + 2840) * (b ^ 1 * (a - b) ^ 7 * (W - a) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c17 : 0 ≤ (4350*W + 10502) * (b ^ 2 * (a - b) ^ 0 * (W - a) ^ 6) :=
    mul_nonneg (by linarith) (by positivity)
  have c18 : 0 ≤ (23390*W + 56470) * (b ^ 2 * (a - b) ^ 1 * (W - a) ^ 5) :=
    mul_nonneg (by linarith) (by positivity)
  have c19 : 0 ≤ (53225*W + 128503) * (b ^ 2 * (a - b) ^ 2 * (W - a) ^ 4) :=
    mul_nonneg (by linarith) (by positivity)
  have c20 : 0 ≤ (66144*W + 159696) * (b ^ 2 * (a - b) ^ 3 * (W - a) ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c21 : 0 ≤ (47944*W + 115752) * (b ^ 2 * (a - b) ^ 4 * (W - a) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c22 : 0 ≤ (19600*W + 47320) * (b ^ 2 * (a - b) ^ 5 * (W - a) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c23 : 0 ≤ (3612*W + 8724) * (b ^ 2 * (a - b) ^ 6 * (W - a) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c24 : 0 ≤ (6488*W + 15664) * (b ^ 3 * (a - b) ^ 0 * (W - a) ^ 5) :=
    mul_nonneg (by linarith) (by positivity)
  have c25 : 0 ≤ (28968*W + 69940) * (b ^ 3 * (a - b) ^ 1 * (W - a) ^ 4) :=
    mul_nonneg (by linarith) (by positivity)
  have c26 : 0 ≤ (53352*W + 128816) * (b ^ 3 * (a - b) ^ 2 * (W - a) ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c27 : 0 ≤ (51576*W + 124528) * (b ^ 3 * (a - b) ^ 3 * (W - a) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c28 : 0 ≤ (26840*W + 64800) * (b ^ 3 * (a - b) ^ 4 * (W - a) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c29 : 0 ≤ (6160*W + 14880) * (b ^ 3 * (a - b) ^ 5 * (W - a) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c30 : 0 ≤ (5520*W + 13328) * (b ^ 4 * (a - b) ^ 0 * (W - a) ^ 4) :=
    mul_nonneg (by linarith) (by positivity)
  have c31 : 0 ≤ (19892*W + 48032) * (b ^ 4 * (a - b) ^ 1 * (W - a) ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c32 : 0 ≤ (28844*W + 69652) * (b ^ 4 * (a - b) ^ 2 * (W - a) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c33 : 0 ≤ (20660*W + 49880) * (b ^ 4 * (a - b) ^ 3 * (W - a) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c34 : 0 ≤ (6300*W + 15220) * (b ^ 4 * (a - b) ^ 4 * (W - a) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c35 : 0 ≤ (2544*W + 6144) * (b ^ 5 * (a - b) ^ 0 * (W - a) ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c36 : 0 ≤ (7372*W + 17808) * (b ^ 5 * (a - b) ^ 1 * (W - a) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c37 : 0 ≤ (8476*W + 20464) * (b ^ 5 * (a - b) ^ 2 * (W - a) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c38 : 0 ≤ (3864*W + 9336) * (b ^ 5 * (a - b) ^ 3 * (W - a) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c39 : 0 ≤ (496*W + 1200) * (b ^ 6 * (a - b) ^ 0 * (W - a) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c40 : 0 ≤ (1448*W + 3496) * (b ^ 6 * (a - b) ^ 1 * (W - a) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c41 : 0 ≤ (1316*W + 3180) * (b ^ 6 * (a - b) ^ 2 * (W - a) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c42 : 0 ≤ (192*W + 464) * (b ^ 7 * (a - b) ^ 1 * (W - a) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  linear_combination c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15 + c16 + c17 + c18 + c19 + c20 + c21 + c22 + c23 + c24 + c25 + c26 + c27 + c28 + c29 + c30 + c31 + c32 + c33 + c34 + c35 + c36 + c37 + c38 + c39 + c40 + c41 + c42 + (239*W^7 - 169*W^6*a - 169*W^6*b + 99*W^6 + 53*W^5*a^2 - 70*W^5*a - 29*W^5*b^2 - 70*W^5*b + 41*W^5 + 58*W^4*a^3 + 29*W^4*a^2*b + 22*W^4*a^2 - 29*W^4*a*b^2 - 29*W^4*a - 12*W^4*b^2 - 29*W^4*b + 17*W^4 - 51*W^3*a^4 + 24*W^3*a^3 + 21*W^3*a^2*b^2 + 12*W^3*a^2*b + 9*W^3*a^2 - 12*W^3*a*b^2 - 12*W^3*a - 5*W^3*b^2 - 12*W^3*b + 7*W^3 + 35*W^2*a^5 + 5*W^2*a^4*b - 21*W^2*a^4 + 10*W^2*a^3*b^2 + 10*W^2*a^3 + 9*W^2*a^2*b^2 + 5*W^2*a^2*b + 4*W^2*a^2 - 5*W^2*a*b^2 - 5*W^2*a - 2*W^2*b^2 - 5*W^2*b + 3*W^2 - W*a^6 + 14*W*a^5 - 7*W*a^4*b^2 + 2*W*a^4*b - 9*W*a^4 + 4*W*a^3*b^2 + 4*W*a^3 + 3*W*a^2*b^2 + 2*W*a^2*b + W*a^2 - 2*W*a*b^2 - 2*W*a - W*b^2 - 2*W*b + W - a^6*b + 7*a^5*b^2 + 7*a^5 - 2*a^4*b^2 + a^4*b - 3*a^4 + 2*a^3*b^2 + 2*a^3 + 3*a^2*b^2 + a^2*b + 2*a^2 - a*b^2 - a - b + 1) * hW

theorem poly_vb1 (h0 : 0 ≤ a) (h1 : a ≤ b) (h2 : b ≤ W) (hW : W ^ 2 + 2 * W = 1) :
    0 ≤ -W*a^4*b^4 + W*a^4 - 4*W*a^3*b^3 - 4*W*a^3*b - 4*W*a*b^3 - 4*W*a*b + W*b^4 - W - a^4*b^4 + 7*a^4*b^3 + a^4*b^2 + 9*a^4*b - a^3*b^4 - 4*a^3*b^3 - 4*a^3*b + a^3 + a^2*b^4 - a^2 + a*b^4 + 4*a*b^3 + 4*a*b - a + b^3 - b^2 - b + 1 := by
  obtain ⟨w1, w2⟩ := width_bounds hW (by linarith)
  have x1 := sub_nonneg.2 h1
  have x2 := sub_nonneg.2 h2
  have c0 : 0 ≤ (239*W + 577) * (a ^ 0 * (b - a) ^ 0 * (W - b) ^ 8) :=
    mul_nonneg (by linarith) (by positivity)
  have c1 : 0 ≤ (1743*W + 4208) * (a ^ 0 * (b - a) ^ 1 * (W - b) ^ 7) :=
    mul_nonneg (by linarith) (by positivity)
  have c2 : 0 ≤ (5439*W + 13131) * (a ^ 0 * (b - a) ^ 2 * (W - b) ^ 6) :=
    mul_nonneg (by linarith) (by positivity)
  have c3 : 0 ≤ (9444*W + 22800) * (a ^ 0 * (b - a) ^ 3 * (W - b) ^ 5) :=
    mul_nonneg (by linarith) (by positivity)
  have c4 : 0 ≤ (9915*W + 23937) * (a ^ 0 * (b - a) ^ 4 * (W - b) ^ 4) :=
    mul_nonneg (by linarith) (by positivity)
  have c5 : 0 ≤ (6379*W + 15400) * (a ^ 0 * (b - a) ^ 5 * (W - b) ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c6 : 0 ≤ (2413*W + 5825) * (a ^ 0 * (b - a) ^ 6 * (W - b) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c7 : 0 ≤ (474*W + 1144) * (a ^ 0 * (b - a) ^ 7 * (W - b) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c8 : 0 ≤ (34*W + 82) * (a ^ 0 * (b - a) ^ 8 * (W - b) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c9 : 0 ≤ (1574*W + 3800) * (a ^ 1 * (b - a) ^ 0 * (W - b) ^ 7) :=
    mul_nonneg (by linarith) (by positivity)
  have c10 : 0 ≤ (9859*W + 23802) * (a ^ 1 * (b - a) ^ 1 * (W - b) ^ 6) :=
    mul_nonneg (by linarith) (by positivity)
  have c11 : 0 ≤ (25767*W + 62208) * (a ^ 1 * (b - a) ^ 2 * (W - b) ^ 5) :=
    mul_nonneg (by linarith) (by positivity)
  have c12 : 0 ≤ (36233*W + 87476) * (a ^ 1 * (b - a) ^ 3 * (W - b) ^ 4) :=
    mul_nonneg (by linarith) (by positivity)
  have c13 : 0 ≤ (29377*W + 70924) * (a ^ 1 * (b - a) ^ 4 * (W - b) ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c14 : 0 ≤ (13572*W + 32766) * (a ^ 1 * (b - a) ^ 5 * (W - b) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c15 : 0 ≤ (3246*W + 7836) * (a ^ 1 * (b - a) ^ 6 * (W - b) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c16 : 0 ≤ (300*W + 724) * (a ^ 1 * (b - a) ^ 7 * (W - b) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c17 : 0 ≤ (4350*W + 10502) * (a ^ 2 * (b - a) ^ 0 * (W - b) ^ 6) :=
    mul_nonneg (by linarith) (by positivity)
  have c18 : 0 ≤ (22782*W + 55002) * (a ^ 2 * (b - a) ^ 1 * (W - b) ^ 5) :=
    mul_nonneg (by linarith) (by positivity)
  have c19 : 0 ≤ (48159*W + 116271) * (a ^ 2 * (b - a) ^ 2 * (W - b) ^ 4) :=
    mul_nonneg (by linarith) (by positivity)
  have c20 : 0 ≤ (52318*W + 126316) * (a ^ 2 * (b - a) ^ 3 * (W - b) ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c21 : 0 ≤ (30617*W + 73925) * (a ^ 2 * (b - a) ^ 4 * (W - b) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c22 : 0 ≤ (9106*W + 21988) * (a ^ 2 * (b - a) ^ 5 * (W - b) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c23 : 0 ≤ (1080*W + 2608) * (a ^ 2 * (b - a) ^ 6 * (W - b) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c24 : 0 ≤ (6488*W + 15664) * (a ^ 3 * (b - a) ^ 0 * (W - b) ^ 5) :=
    mul_nonneg (by linarith) (by positivity)
  have c25 : 0 ≤ (27356*W + 66048) * (a ^ 3 * (b - a) ^ 1 * (W - b) ^ 4) :=
    mul_nonneg (by linarith) (by positivity)
  have c26 : 0 ≤ (44500*W + 107448) * (a ^ 3 * (b - a) ^ 2 * (W - b) ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c27 : 0 ≤ (34878*W + 84228) * (a ^ 3 * (b - a) ^ 3 * (W - b) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c28 : 0 ≤ (13278*W + 32076) * (a ^ 3 * (b - a) ^ 4 * (W - b) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c29 : 0 ≤ (2032*W + 4912) * (a ^ 3 * (b - a) ^ 5 * (W - b) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c30 : 0 ≤ (5520*W + 13328) * (a ^ 4 * (b - a) ^ 0 * (W - b) ^ 4) :=
    mul_nonneg (by linarith) (by positivity)
  have c31 : 0 ≤ (17724*W + 42800) * (a ^ 4 * (b - a) ^ 1 * (W - b) ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c32 : 0 ≤ (20624*W + 49820) * (a ^ 4 * (b - a) ^ 2 * (W - b) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c33 : 0 ≤ (10548*W + 25500) * (a ^ 4 * (b - a) ^ 3 * (W - b) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c34 : 0 ≤ (2138*W + 5178) * (a ^ 4 * (b - a) ^ 4 * (W - b) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c35 : 0 ≤ (2544*W + 6144) * (a ^ 5 * (b - a) ^ 0 * (W - b) ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c36 : 0 ≤ (5700*W + 13776) * (a ^ 5 * (b - a) ^ 1 * (W - b) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c37 : 0 ≤ (4300*W + 10408) * (a ^ 5 * (b - a) ^ 2 * (W - b) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c38 : 0 ≤ (1236*W + 3004) * (a ^ 5 * (b - a) ^ 3 * (W - b) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c39 : 0 ≤ (496*W + 1200) * (a ^ 6 * (b - a) ^ 0 * (W - b) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c40 : 0 ≤ (696*W + 1688) * (a ^ 6 * (b - a) ^ 1 * (W - b) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c41 : 0 ≤ (348*W + 852) * (a ^ 6 * (b - a) ^ 2 * (W - b) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c42 : 0 ≤ (32*W + 80) * (a ^ 7 * (b - a) ^ 1 * (W - b) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  linear_combination c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15 + c16 + c17 + c18 + c19 + c20 + c21 + c22 + c23 + c24 + c25 + c26 + c27 + c28 + c29 + c30 + c31 + c32 + c33 + c34 + c35 + c36 + c37 + c38 + c39 + c40 + c41 + c42 + (239*W^7 - 169*W^6*a - 169*W^6*b + 99*W^6 - 70*W^5*a^2 + 164*W^5*a*b - 70*W^5*a - 70*W^5*b^2 - 70*W^5*b + 41*W^5 + 29*W^4*a^3 - 29*W^4*a^2 + 68*W^4*a*b - 29*W^4*a + 29*W^4*b^3 - 29*W^4*b^2 - 29*W^4*b + 17*W^4 + 5*W^3*a^4 - 68*W^3*a^3*b + 12*W^3*a^3 - 12*W^3*a^2 + 28*W^3*a*b^3 + 28*W^3*a*b - 12*W^3*a + 5*W^3*b^4 + 12*W^3*b^3 - 12*W^3*b^2 - 12*W^3*b + 7*W^3 + 45*W^2*a^4*b + 2*W^2*a^4 - 28*W^2*a^3*b + 5*W^2*a^3 - 5*W^2*a^2 + 5*W^2*a*b^4 + 12*W^2*a*b^3 + 12*W^2*a*b - 5*W^2*a + 2*W^2*b^4 + 5*W^2*b^3 - 5*W^2*b^2 - 5*W^2*b + 3*W^2 + 2*W*a^4*b^2 + 18*W*a^4*b + W*a^4 - 12*W*a^3*b^3 - 12*W*a^3*b + 2*W*a^3 + 2*W*a^2*b^4 - 2*W*a^2 + 2*W*a*b^4 + 4*W*a*b^3 + 4*W*a*b - 2*W*a + W*b^4 + 2*W*b^3 - 2*W*b^2 - 2*W*b + W + 7*a^4*b^3 + a^4*b^2 + 9*a^4*b - a^3*b^4 - 4*a^3*b^3 - 4*a^3*b + a^3 + a^2*b^4 - a^2 + a*b^4 + 4*a*b^3 + 4*a*b - a + b^3 - b^2 - b + 1) * hW

theorem poly_vb2 (h0 : 0 ≤ b) (h1 : b ≤ a) (h2 : a ≤ W) (hW : W ^ 2 + 2 * W = 1) :
    0 ≤ -W*a^4*b^4 + W*a^4 - 4*W*a^3*b^3 - 4*W*a^3*b - 4*W*a*b^3 - 4*W*a*b + W*b^4 - W - a^4*b^4 + 5*a^4*b^3 + a^4*b^2 + 7*a^4*b + a^3*b^4 - 4*a^3*b^3 - 4*a^3*b - a^3 + a^2*b^4 + 4*a^2*b^3 + 4*a^2*b - a^2 - a*b^4 + 4*a*b^3 + 4*a*b + a - b^3 - b^2 - 3*b + 1 := by
  obtain ⟨w1, w2⟩ := width_bounds hW (by linarith)
  have x1 := sub_nonneg.2 h1
  have x2 := sub_nonneg.2 h2
  have c0 : 0 ≤ (239*W + 577) * (b ^ 0 * (a - b) ^ 0 * (W - a) ^ 8) :=
    mul_nonneg (by linarith) (by positivity)
  have c1 : 0 ≤ (2081*W + 5024) * (b ^ 0 * (a - b) ^ 1 * (W - a) ^ 7) :=
    mul_nonneg (by linarith) (by positivity)
  have c2 : 0 ≤ (7805*W + 18843) * (b ^ 0 * (a - b) ^ 2 * (W - a) ^ 6) :=
    mul_nonneg (by linarith) (by positivity)
  have c3 : 0 ≤ (16484*W + 39796) * (b ^ 0 * (a - b) ^ 3 * (W - a) ^ 5) :=
    mul_nonneg (by linarith) (by positivity)
  have c4 : 0 ≤ (21455*W + 51797) * (b ^ 0 * (a - b) ^ 4 * (W - a) ^ 4) :=
    mul_nonneg (by linarith) (by positivity)
  have c5 : 0 ≤ (17629*W + 42560) * (b ^ 0 * (a - b) ^ 5 * (W - a) ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c6 : 0 ≤ (8931*W + 21561) * (b ^ 0 * (a - b) ^ 6 * (W - a) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c7 : 0 ≤ (2550*W + 6156) * (b ^ 0 * (a - b) ^ 7 * (W - a) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c8 : 0 ≤ (314*W + 758) * (b ^ 0 * (a - b) ^ 8 * (W - a) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c9 : 0 ≤ (1574*W + 3800) * (b ^ 1 * (a - b) ^ 0 * (W - a) ^ 7) :=
    mul_nonneg (by linarith) (by positivity)
  have c10 : 0 ≤ (12225*W + 29514) * (b ^ 1 * (a - b) ^ 1 * (W - a) ^ 6) :=
    mul_nonneg (by linarith) (by positivity)
  have c11 : 0 ≤ (39905*W + 96340) * (b ^ 1 * (a - b) ^ 2 * (W - a) ^ 5) :=
    mul_nonneg (by linarith) (by positivity)
  have c12 : 0 ≤ (71047*W + 171524) * (b ^ 1 * (a - b) ^ 3 * (W - a) ^ 4) :=
    mul_nonneg (by linarith) (by positivity)
  have c13 : 0 ≤ (74603*W + 180108) * (b ^ 1 * (a - b) ^ 4 * (W - a) ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c14 : 0 ≤ (46256*W + 111670) * (b ^ 1 * (a - b) ^ 5 * (W - a) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c15 : 0 ≤ (15698*W + 37896) * (b ^ 1 * (a - b) ^ 6 * (W - a) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c16 : 0 ≤ (2252*W + 5436) * (b ^ 1 * (a - b) ^ 7 * (W - a) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c17 : 0 ≤ (4350*W + 10502) * (b ^ 2 * (a - b) ^ 0 * (W - a) ^ 6) :=
    mul_nonneg (by linarith) (by positivity)
  have c18 : 0 ≤ (29938*W + 72278) * (b ^ 2 * (a - b) ^ 1 * (W - a) ^ 5) :=
    mul_nonneg (by linarith) (by positivity)
  have c19 : 0 ≤ (83361*W + 201255) * (b ^ 2 * (a - b) ^ 2 * (W - a) ^ 4) :=
    mul_nonneg (by linarith) (by positivity)
  have c20 : 0 ≤ (120722*W + 291452) * (b ^ 2 * (a - b) ^ 3 * (W - a) ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c21 : 0 ≤ (96267*W + 232405) * (b ^ 2 * (a - b) ^ 4 * (W - a) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c22 : 0 ≤ (40222*W + 97096) * (b ^ 2 * (a - b) ^ 5 * (W - a) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c23 : 0 ≤ (6904*W + 16664) * (b ^ 2 * (a - b) ^ 6 * (W - a) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c24 : 0 ≤ (6488*W + 15664) * (b ^ 3 * (a - b) ^ 0 * (W - a) ^ 5) :=
    mul_nonneg (by linarith) (by positivity)
  have c25 : 0 ≤ (39284*W + 94844) * (b ^ 3 * (a - b) ^ 1 * (W - a) ^ 4) :=
    mul_nonneg (by linarith) (by positivity)
  have c26 : 0 ≤ (90680*W + 218928) * (b ^ 3 * (a - b) ^ 2 * (W - a) ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c27 : 0 ≤ (101054*W + 243964) * (b ^ 3 * (a - b) ^ 3 * (W - a) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c28 : 0 ≤ (54898*W + 132520) * (b ^ 3 * (a - b) ^ 4 * (W - a) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c29 : 0 ≤ (11728*W + 28304) * (b ^ 3 * (a - b) ^ 5 * (W - a) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c30 : 0 ≤ (5520*W + 13328) * (b ^ 4 * (a - b) ^ 0 * (W - a) ^ 4) :=
    mul_nonneg (by linarith) (by positivity)
  have c31 : 0 ≤ (29476*W + 71168) * (b ^ 4 * (a - b) ^ 1 * (W - a) ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c32 : 0 ≤ (54172*W + 130788) * (b ^ 4 * (a - b) ^ 2 * (W - a) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c33 : 0 ≤ (42092*W + 101604) * (b ^ 4 * (a - b) ^ 3 * (W - a) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c34 : 0 ≤ (11922*W + 28766) * (b ^ 4 * (a - b) ^ 4 * (W - a) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c35 : 0 ≤ (2544*W + 6144) * (b ^ 5 * (a - b) ^ 0 * (W - a) ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c36 : 0 ≤ (12556*W + 30320) * (b ^ 5 * (a - b) ^ 1 * (W - a) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c37 : 0 ≤ (17188*W + 41488) * (b ^ 5 * (a - b) ^ 2 * (W - a) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c38 : 0 ≤ (7252*W + 17492) * (b ^ 5 * (a - b) ^ 3 * (W - a) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c39 : 0 ≤ (496*W + 1200) * (b ^ 6 * (a - b) ^ 0 * (W - a) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c40 : 0 ≤ (2920*W + 7048) * (b ^ 6 * (a - b) ^ 1 * (W - a) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c41 : 0 ≤ (2444*W + 5892) * (b ^ 6 * (a - b) ^ 2 * (W - a) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c42 : 0 ≤ (352*W + 848) * (b ^ 7 * (a - b) ^ 1 * (W - a) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  linear_combination c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15 + c16 + c17 + c18 + c19 + c20 + c21 + c22 + c23 + c24 + c25 + c26 + c27 + c28 + c29 + c30 + c31 + c32 + c33 + c34 + c35 + c36 + c37 + c38 + c39 + c40 + c41 + c42 + (239*W^7 + 169*W^6*a - 507*W^6*b + 99*W^6 - 70*W^5*a^2 + 164*W^5*a*b + 70*W^5*a - 70*W^5*b^2 - 210*W^5*b + 41*W^5 - 29*W^4*a^3 + 116*W^4*a^2*b - 29*W^4*a^2 + 68*W^4*a*b + 29*W^4*a - 29*W^4*b^3 - 29*W^4*b^2 - 87*W^4*b + 17*W^4 + 5*W^3*a^4 - 68*W^3*a^3*b - 12*W^3*a^3 + 48*W^3*a^2*b - 12*W^3*a^2 + 28*W^3*a*b^3 + 28*W^3*a*b + 12*W^3*a + 5*W^3*b^4 - 12*W^3*b^3 - 12*W^3*b^2 - 36*W^3*b + 7*W^3 + 35*W^2*a^4*b + 2*W^2*a^4 - 28*W^2*a^3*b - 5*W^2*a^3 + 20*W^2*a^2*b^3 + 20*W^2*a^2*b - 5*W^2*a^2 - 5*W^2*a*b^4 + 12*W^2*a*b^3 + 12*W^2*a*b + 5*W^2*a + 2*W^2*b^4 - 5*W^2*b^3 - 5*W^2*b^2 - 15*W^2*b + 3*W^2 + 2*W*a^4*b^2 + 14*W*a^4*b + W*a^4 - 12*W*a^3*b^3 - 12*W*a^3*b - 2*W*a^3 + 2*W*a^2*b^4 + 8*W*a^2*b^3 + 8*W*a^2*b - 2*W*a^2 - 2*W*a*b^4 + 4*W*a*b^3 + 4*W*a*b + 2*W*a + W*b^4 - 2*W*b^3 - 2*W*b^2 - 6*W*b + W + 5*a^4*b^3 + a^4*b^2 + 7*a^4*b + a^3*b^4 - 4*a^3*b^3 - 4*a^3*b - a^3 + a^2*b^4 + 4*a^2*b^3 + 4*a^2*b - a^2 - a*b^4 + 4*a*b^3 + 4*a*b + a - b^3 - b^2 - 3*b + 1) * hW

theorem poly_va3 (ha : 0 ≤ a) (ha' : a ≤ W) (hb : 0 ≤ b) (hb' : b ≤ W) (hW : W ^ 2 + 2 * W = 1) :
    0 ≤ -W*a^6*b^2 - W*a^6 - 3*W*a^4*b^2 - 3*W*a^4 - 3*W*a^2*b^2 - 3*W*a^2 - W*b^2 - W - a^6*b^2 + a^6*b + 7*a^5*b^2 + 4*a^5*b + 7*a^5 - 2*a^4*b^2 - a^4*b - 3*a^4 + 2*a^3*b^2 + 2*a^3 + 3*a^2*b^2 - a^2*b + 2*a^2 - a*b^2 - 4*a*b - a + b + 1 := by
  obtain ⟨w1, w2⟩ := width_bounds hW (by linarith)
  have x1 := sub_nonneg.2 ha'
  have x2 := sub_nonneg.2 hb'
  have c0 : 0 ≤ (239*W + 577) * (a ^ 0 * (W - a) ^ 6 * b ^ 0 * (W - b) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c1 : 0 ≤ (647*W + 1562) * (a ^ 0 * (W - a) ^ 6 * b ^ 1 * (W - b) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c2 : 0 ≤ (379*W + 915) * (a ^ 0 * (W - a) ^ 6 * b ^ 2 * (W - b) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c3 : 0 ≤ (1265*W + 3054) * (a ^ 1 * (W - a) ^ 5 * b ^ 0 * (W - b) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c4 : 0 ≤ (3264*W + 7880) * (a ^ 1 * (W - a) ^ 5 * b ^ 1 * (W - b) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c5 : 0 ≤ (1796*W + 4336) * (a ^ 1 * (W - a) ^ 5 * b ^ 2 * (W - b) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c6 : 0 ≤ (2793*W + 6743) * (a ^ 2 * (W - a) ^ 4 * b ^ 0 * (W - b) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c7 : 0 ≤ (6692*W + 16156) * (a ^ 2 * (W - a) ^ 4 * b ^ 1 * (W - b) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c8 : 0 ≤ (3340*W + 8064) * (a ^ 2 * (W - a) ^ 4 * b ^ 2 * (W - b) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c9 : 0 ≤ (3360*W + 8112) * (a ^ 3 * (W - a) ^ 3 * b ^ 0 * (W - b) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c10 : 0 ≤ (7184*W + 17344) * (a ^ 3 * (W - a) ^ 3 * b ^ 1 * (W - b) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c11 : 0 ≤ (3048*W + 7360) * (a ^ 3 * (W - a) ^ 3 * b ^ 2 * (W - b) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c12 : 0 ≤ (2336*W + 5640) * (a ^ 4 * (W - a) ^ 2 * b ^ 0 * (W - b) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c13 : 0 ≤ (4228*W + 10208) * (a ^ 4 * (W - a) ^ 2 * b ^ 1 * (W - b) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c14 : 0 ≤ (1316*W + 3180) * (a ^ 4 * (W - a) ^ 2 * b ^ 2 * (W - b) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c15 : 0 ≤ (908*W + 2192) * (a ^ 5 * (W - a) ^ 1 * b ^ 0 * (W - b) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c16 : 0 ≤ (1312*W + 3168) * (a ^ 5 * (W - a) ^ 1 * b ^ 1 * (W - b) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c17 : 0 ≤ (192*W + 464) * (a ^ 5 * (W - a) ^ 1 * b ^ 2 * (W - b) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c18 : 0 ≤ (164*W + 396) * (a ^ 6 * (W - a) ^ 0 * b ^ 0 * (W - b) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c19 : 0 ≤ (192*W + 464) * (a ^ 6 * (W - a) ^ 0 * b ^ 1 * (W - b) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  linear_combination c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15 + c16 + c17 + c18 + c19 + (239*W^7 - 169*W^6*a + 169*W^6*b + 99*W^6 + 53*W^5*a^2 - 280*W^5*a*b - 70*W^5*a - 29*W^5*b^2 + 70*W^5*b + 41*W^5 + 58*W^4*a^3 - 29*W^4*a^2*b + 22*W^4*a^2 - 29*W^4*a*b^2 - 116*W^4*a*b - 29*W^4*a - 12*W^4*b^2 + 29*W^4*b + 17*W^4 - 51*W^3*a^4 + 24*W^3*a^3 + 21*W^3*a^2*b^2 - 12*W^3*a^2*b + 9*W^3*a^2 - 12*W^3*a*b^2 - 48*W^3*a*b - 12*W^3*a - 5*W^3*b^2 + 12*W^3*b + 7*W^3 + 35*W^2*a^5 - 5*W^2*a^4*b - 21*W^2*a^4 + 10*W^2*a^3*b^2 + 10*W^2*a^3 + 9*W^2*a^2*b^2 - 5*W^2*a^2*b + 4*W^2*a^2 - 5*W^2*a*b^2 - 20*W^2*a*b - 5*W^2*a - 2*W^2*b^2 + 5*W^2*b + 3*W^2 - W*a^6 + 8*W*a^5*b + 14*W*a^5 - 7*W*a^4*b^2 - 2*W*a^4*b - 9*W*a^4 + 4*W*a^3*b^2 + 4*W*a^3 + 3*W*a^2*b^2 - 2*W*a^2*b + W*a^2 - 2*W*a*b^2 - 8*W*a*b - 2*W*a - W*b^2 + 2*W*b + W + a^6*b + 7*a^5*b^2 + 4*a^5*b + 7*a^5 - 2*a^4*b^2 - a^4*b - 3*a^4 + 2*a^3*b^2 + 2*a^3 + 3*a^2*b^2 - a^2*b + 2*a^2 - a*b^2 - 4*a*b - a + b + 1) * hW

theorem poly_vb3 (ha : 0 ≤ a) (ha' : a ≤ W) (hb : 0 ≤ b) (hb' : b ≤ W) (hW : W ^ 2 + 2 * W = 1) :
    0 ≤ -W*a^4*b^4 + W*a^4 - 4*W*a^3*b^3 - 4*W*a^3*b - 4*W*a*b^3 - 4*W*a*b + W*b^4 - W - a^4*b^4 + 7*a^4*b^3 + a^4*b^2 + 9*a^4*b + a^3*b^4 - a^3 + a^2*b^4 - a^2 - a*b^4 + a + b^3 - b^2 - b + 1 := by
  obtain ⟨w1, w2⟩ := width_bounds hW (by linarith)
  have x1 := sub_nonneg.2 ha'
  have x2 := sub_nonneg.2 hb'
  have c0 : 0 ≤ (239*W + 577) * (a ^ 0 * (W - a) ^ 4 * b ^ 0 * (W - b) ^ 4) :=
    mul_nonneg (by linarith) (by positivity)
  have c1 : 0 ≤ (787*W + 1900) * (a ^ 0 * (W - a) ^ 4 * b ^ 1 * (W - b) ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c2 : 0 ≤ (857*W + 2069) * (a ^ 0 * (W - a) ^ 4 * b ^ 2 * (W - b) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c3 : 0 ≤ (338*W + 816) * (a ^ 0 * (W - a) ^ 4 * b ^ 3 * (W - b) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c4 : 0 ≤ (34*W + 82) * (a ^ 0 * (W - a) ^ 4 * b ^ 4 * (W - b) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c5 : 0 ≤ (1125*W + 2716) * (a ^ 1 * (W - a) ^ 3 * b ^ 0 * (W - b) ^ 4) :=
    mul_nonneg (by linarith) (by positivity)
  have c6 : 0 ≤ (3708*W + 8952) * (a ^ 1 * (W - a) ^ 3 * b ^ 1 * (W - b) ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c7 : 0 ≤ (4094*W + 9884) * (a ^ 1 * (W - a) ^ 3 * b ^ 2 * (W - b) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c8 : 0 ≤ (1660*W + 4008) * (a ^ 1 * (W - a) ^ 3 * b ^ 3 * (W - b) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c9 : 0 ≤ (164*W + 396) * (a ^ 1 * (W - a) ^ 3 * b ^ 4 * (W - b) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c10 : 0 ≤ (1871*W + 4517) * (a ^ 2 * (W - a) ^ 2 * b ^ 0 * (W - b) ^ 4) :=
    mul_nonneg (by linarith) (by positivity)
  have c11 : 0 ≤ (6122*W + 14780) * (a ^ 2 * (W - a) ^ 2 * b ^ 1 * (W - b) ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c12 : 0 ≤ (6720*W + 16224) * (a ^ 2 * (W - a) ^ 2 * b ^ 2 * (W - b) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c13 : 0 ≤ (2672*W + 6452) * (a ^ 2 * (W - a) ^ 2 * b ^ 3 * (W - b) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c14 : 0 ≤ (220*W + 532) * (a ^ 2 * (W - a) ^ 2 * b ^ 4 * (W - b) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c15 : 0 ≤ (1294*W + 3124) * (a ^ 3 * (W - a) ^ 1 * b ^ 0 * (W - b) ^ 4) :=
    mul_nonneg (by linarith) (by positivity)
  have c16 : 0 ≤ (4132*W + 9976) * (a ^ 3 * (W - a) ^ 1 * b ^ 1 * (W - b) ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c17 : 0 ≤ (4352*W + 10508) * (a ^ 3 * (W - a) ^ 1 * b ^ 2 * (W - b) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c18 : 0 ≤ (1536*W + 3712) * (a ^ 3 * (W - a) ^ 1 * b ^ 3 * (W - b) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  have c19 : 0 ≤ (32*W + 80) * (a ^ 3 * (W - a) ^ 1 * b ^ 4 * (W - b) ^ 0) :=
    mul_nonneg (by linarith) (by positivity)
  have c20 : 0 ≤ (314*W + 758) * (a ^ 4 * (W - a) ^ 0 * b ^ 0 * (W - b) ^ 4) :=
    mul_nonneg (by linarith) (by positivity)
  have c21 : 0 ≤ (996*W + 2404) * (a ^ 4 * (W - a) ^ 0 * b ^ 1 * (W - b) ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c22 : 0 ≤ (1036*W + 2500) * (a ^ 4 * (W - a) ^ 0 * b ^ 2 * (W - b) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c23 : 0 ≤ (352*W + 848) * (a ^ 4 * (W - a) ^ 0 * b ^ 3 * (W - b) ^ 1) :=
    mul_nonneg (by linarith) (by positivity)
  linear_combination c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15 + c16 + c17 + c18 + c19 + c20 + c21 + c22 + c23 + (239*W^7 + 169*W^6*a - 169*W^6*b + 99*W^6 - 70*W^5*a^2 - 116*W^5*a*b + 70*W^5*a - 70*W^5*b^2 - 70*W^5*b + 41*W^5 - 29*W^4*a^3 - 29*W^4*a^2 - 48*W^4*a*b + 29*W^4*a + 29*W^4*b^3 - 29*W^4*b^2 - 29*W^4*b + 17*W^4 + 5*W^3*a^4 - 20*W^3*a^3*b - 12*W^3*a^3 - 12*W^3*a^2 - 20*W^3*a*b^3 - 20*W^3*a*b + 12*W^3*a + 5*W^3*b^4 + 12*W^3*b^3 - 12*W^3*b^2 - 12*W^3*b + 7*W^3 + 45*W^2*a^4*b + 2*W^2*a^4 - 8*W^2*a^3*b - 5*W^2*a^3 - 5*W^2*a^2 - 5*W^2*a*b^4 - 8*W^2*a*b^3 - 8*W^2*a*b + 5*W^2*a + 2*W^2*b^4 + 5*W^2*b^3 - 5*W^2*b^2 - 5*W^2*b + 3*W^2 + 2*W*a^4*b^2 + 18*W*a^4*b + W*a^4 - 4*W*a^3*b^3 - 4*W*a^3*b - 2*W*a^3 + 2*W*a^2*b^4 - 2*W*a^2 - 2*W*a*b^4 - 4*W*a*b^3 - 4*W*a*b + 2*W*a + W*b^4 + 2*W*b^3 - 2*W*b^2 - 2*W*b + W + 7*a^4*b^3 + a^4*b^2 + 9*a^4*b + a^3*b^4 - a^3 + a^2*b^4 - a^2 - a*b^4 + a + b^3 - b^2 - b + 1) * hW

end Theory
