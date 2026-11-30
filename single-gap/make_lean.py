"""Serialize the same integer enclosure rows for an independent Lean kernel check."""
import csv
import sys
from fractions import Fraction
from pathlib import Path


def tick(value):
    f = 40*Fraction(value)
    assert f.denominator == 1
    return f.numerator


def generate(rows):
    header = """prelude
import Init.Prelude

/-! Verify the exact integer margin comparisons and parameter coverage of the
one-long-gap enclosures. One parameter tick is 1/40 and the integer scale is
2^80. The outward enclosures are computed by verify.py. -/
namespace LongGapCertificate

structure Row where
  low : Nat
  high : Nat
  lowerD : Nat
  upperU : Nat
  upperLimit : Nat

def scale : Nat := 1208925819614629174706176

def margins (r : Row) : Prop :=
  And (LT.lt (Nat.mul 51 (Nat.mul r.upperU r.upperU))
             (Nat.mul 100 (Nat.mul scale r.lowerD)))
      (LT.lt (Nat.mul 31 (Nat.mul r.upperLimit r.upperLimit))
             (Nat.mul 100 (Nat.mul scale r.lowerD)))

inductive Covers : Nat → List Row → Prop where
  | tail (r : Row) : Eq r.high 0 → margins r →
      Covers r.low (List.cons r List.nil)
  | next (r : Row) {rs : List Row} : LT.lt r.low r.high → margins r →
      Covers r.high rs → Covers r.low (List.cons r rs)

"""
    lines = [header]
    for i, (low,high,d,u,v) in enumerate(rows):
        hi=0 if high=='infinity' else tick(high)
        lines.append(f'def row{i} : Row := Row.mk {tick(low)} {hi} {d} {u} {v}')
        lines.append(f'theorem margin{i} : margins row{i} := '
                     'And.intro (of_decide_eq_true rfl) (of_decide_eq_true rfl)')
    last=len(rows)-1
    lines.append(f'def rows{last} : List Row := List.cons row{last} List.nil')
    lines.append(f'theorem cover{last} : Covers {tick(rows[last][0])} rows{last} := '
                 f'Covers.tail row{last} rfl margin{last}')
    for i in range(last-1,-1,-1):
        lines.append(f'def rows{i} : List Row := List.cons row{i} rows{i+1}')
        lines.append(f'theorem cover{i} : Covers {tick(rows[i][0])} rows{i} := '
                     f'Covers.next row{i} (of_decide_eq_true rfl) margin{i} cover{i+1}')
    lines.append('theorem all_enclosures : Covers 0 rows0 := cover0')
    lines.append('#print axioms all_enclosures\nend LongGapCertificate\n')
    return '\n'.join(lines)


if __name__ == '__main__':
    with open(sys.argv[1], newline='') as f:
        data = list(csv.reader(f))
    Path(sys.argv[2]).write_text(generate(data))
