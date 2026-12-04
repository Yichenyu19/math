import Lean

namespace LatinCounterexample

abbrev Row := List Nat
abbrev Columns := List (List Nat)

-- Inserting the next largest symbol at every position enumerates all
-- permutations of 1,...,n exactly once.
def insertEverywhere (a : Nat) : Row → List Row
  | [] => [[a]]
  | x :: xs => (a :: x :: xs) :: (insertEverywhere a xs).map (fun r => x :: r)

def rows : Nat → List Row
  | 0 => [[]]
  | n+1 => (rows n).flatMap (insertEverywhere (n+1))

-- Columns are labeled; rows are attached from the bottom upwards.
def compatible : Row → Columns → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, c :: cs => !c.contains a && compatible as cs

def addRow : Row → Columns → Columns
  | [], cs => cs
  | _ :: _, [] => []
  | a :: as, c :: cs => (a :: c) :: addRow as cs

def states : List Nat → Columns → List Columns
  | [], cs => [cs]
  | n :: ns, cs =>
      ((rows n).filter (fun r => compatible r cs)).flatMap
        (fun r => states ns (addRow r cs))

def LT (p : List Nat) : Nat :=
  (states p.reverse (List.replicate (p.headD 0) [])).length

-- Select labeled row subsets, preserving the inherited partition order.
def subshapes : List Nat → List (List Nat)
  | [] => [[]]
  | n :: ns =>
    let a := subshapes ns
    a ++ a.map (fun q => n :: q)

def wide (p : List Nat) : Bool :=
  (subshapes p).all fun q =>
    (List.range (q.length + 1)).all fun j =>
      ((q.map (Nat.min j)).sum <= (q.take j).sum)

def mu : List Nat := [6,6,4,3,2,1]
def lam : List Nat := [6,6,4,3,3,1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem counts : LT mu = 88 ∧ LT lam = 64 := by
  decide

theorem wide_pair : wide mu = true ∧ wide lam = true := by decide

theorem nonfinal_addition :
    lam.length = mu.length ∧ 4 < lam.length - 1 ∧
    lam[4]! = mu[4]! + 1 ∧
    (List.range mu.length).all (fun j => j == 4 || lam[j]! == mu[j]!) = true := by
  decide

theorem monotonicity_failure : LT lam < LT mu := by
  rw [counts.1, counts.2]
  decide

#print axioms counts
#print axioms wide_pair
#print axioms nonfinal_addition
#print axioms monotonicity_failure

-- Literal same-length partition and nonfinal single-cell extension.
def isPartition (p : List Nat) : Bool :=
  p.all (fun n => n > 0) && (p.zip p.tail).all (fun (a,b) => a >= b)

def addsCell (p q : List Nat) (i : Nat) : Prop :=
  q.length = p.length ∧ i < q.length - 1 ∧
  q[i]! = p[i]! + 1 ∧
  (List.range p.length).all (fun j => j == i || q[j]! == p[j]!) = true

def Conjecture61 : Prop :=
  ∀ p q : List Nat, isPartition p = true → isPartition q = true →
    wide p = true → wide q = true →
    (∃ i : Nat, addsCell p q i) → LT p ≤ LT q

theorem partition_pair : isPartition mu = true ∧ isPartition lam = true := by decide

theorem refutes_conjecture61 : ¬ Conjecture61 := by
  intro h
  have hle := h mu lam partition_pair.1 partition_pair.2 wide_pair.1 wide_pair.2
    ⟨4, nonfinal_addition⟩
  exact Nat.not_le_of_gt monotonicity_failure hle

#print axioms partition_pair
#print axioms refutes_conjecture61

end LatinCounterexample

