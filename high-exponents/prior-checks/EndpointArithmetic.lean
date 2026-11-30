prelude
import Init.Prelude

/-! Strict rational comparisons for the endpoint used in the Hermite proof.
    Only nonnegative rationals occur. Fractions stay unreduced. The analytic
    log and exp remainder theorems relating these sums to real numbers are
    supplied in the proof note. No real function is postulated in this file. -/
namespace EndpointArithmetic

structure Q where
  num : Nat
  den : Nat

def num (n : Nat) : Q := ⟨n,1⟩
def add (a b : Q) : Q := ⟨Nat.add (Nat.mul a.num b.den) (Nat.mul b.num a.den), Nat.mul a.den b.den⟩
def mul (a b : Q) : Q := ⟨Nat.mul a.num b.num, Nat.mul a.den b.den⟩
def lt (a b : Q) : Prop := LT.lt (Nat.mul a.num b.den) (Nat.mul b.num a.den)

def logTerm (k : Nat) : Q :=
  let odd := Nat.succ (Nat.mul 2 k)
  ⟨2, Nat.mul odd (Nat.pow 3 odd)⟩

def logSum : Nat → Q
  | 0 => num 0
  | Nat.succ k => add (logSum k) (logTerm k)

def logLow : Q := ⟨6931471805599453094,10000000000000000000⟩
def logHigh : Q := ⟨6931471805599453095,10000000000000000000⟩

theorem logLowComparison : lt logLow (logSum 23) := Nat.le_of_ble_eq_true rfl
theorem logHighComparison : lt (add (logSum 23) (mul ⟨9,8⟩ (logTerm 23))) logHigh :=
  Nat.le_of_ble_eq_true rfl

-- Horner evaluation of sum x^j/j!, avoiding repeated denominators.
def expHorner (x : Q) : Nat → Nat → Q
  | 0, _ => num 1
  | Nat.succ n, k => add (num 1) (mul (mul x ⟨1,Nat.succ k⟩) (expHorner x n (Nat.succ k)))

def expSum (x : Q) : Q := expHorner x 12 0

def fact : Nat → Nat
  | 0 => 1
  | Nat.succ n => Nat.mul (Nat.succ n) (fact n)

def expUpper (x : Q) : Q :=
  let term : Q := ⟨Nat.pow x.num 13, Nat.mul (Nat.pow x.den 13) (fact 13)⟩
  add (expSum x) (mul ⟨14,13⟩ term)

-- r = p - 4. The sign test is 32 L (3+r) exp(rL)
-- versus 16 (4+r) exp(rL) + 2 L (3+r).
def lhs (r l e : Q) : Q := mul (num 32) (mul l (mul (add (num 3) r) e))
def rhs (r l e : Q) : Q := add (mul (num 16) (mul (add (num 4) r) e))
                               (mul (num 2) (mul l (add (num 3) r)))

def rLow : Q := ⟨21093041198,100000000000⟩
def rHigh : Q := ⟨21093041200,100000000000⟩

theorem expInputBelowOne : lt (mul rHigh logHigh) (num 1) := Nat.le_of_ble_eq_true rfl

theorem leftEndpointSign :
    lt (lhs rLow logHigh (expUpper (mul rLow logHigh)))
       (rhs rLow logLow (expSum (mul rLow logLow))) := Nat.le_of_ble_eq_true rfl

theorem rightEndpointSign :
    lt (rhs rHigh logHigh (expUpper (mul rHigh logHigh)))
       (lhs rHigh logLow (expSum (mul rHigh logLow))) := Nat.le_of_ble_eq_true rfl

#print axioms logLowComparison
#print axioms logHighComparison
#print axioms expInputBelowOne
#print axioms leftEndpointSign
#print axioms rightEndpointSign
end EndpointArithmetic
