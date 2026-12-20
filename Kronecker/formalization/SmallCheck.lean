import Std

/-! 这里核对 S₆ 整数表及单峰性矛盾。表示论与外幂分块论证见英文稿。 -/
namespace KroneckerCheck

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * factorial n

def parts : Nat → Nat → Nat → List (List Nat)
  | _, 0, _ => [[]]
  | 0, _+1, _ => []
  | fuel+1, n+1, bound =>
    (List.range (min (n+1) bound)).reverse.flatMap fun j ↦
      (parts fuel (n-j) (j+1)).map ((j+1) :: ·)

def classes := parts 6 6 6

def classSize (a : List Nat) : Nat :=
  let z := (List.range 6).foldl (fun z j ↦
      let m := a.count (j+1)
      z * (j+1)^m * factorial m) 1
  factorial 6 / z

def subsets : List Nat → Nat → Nat
  | [], n => if n = 0 then 1 else 0
  | d :: a, n => subsets a n + if d ≤ n then subsets a (n-d) else 0

def chi (a : List Nat) : Int := (subsets a 3 : Int) - (subsets a 2 : Int)
def term (a : List Nat) : Int := (classSize a : Int) * (chi a)^3

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem cycle_types : classes =
    [[6],[5,1],[4,2],[4,1,1],[3,3],[3,2,1],[3,1,1,1],
     [2,2,2],[2,2,1,1],[2,1,1,1,1],[1,1,1,1,1,1]] := by decide +kernel

theorem class_sizes : classes.map classSize =
    [120,144,90,90,40,120,40,15,45,15,1] := by decide +kernel

theorem characters : classes.map chi =
    [0,0,-1,-1,2,1,-1,-3,1,1,5] := by decide +kernel

theorem contributions : classes.map term =
    [0,0,-90,-90,320,120,-40,-405,45,15,125] := by decide +kernel

theorem mass : (classes.map classSize).sum = factorial 6 := by decide +kernel

theorem inner_product : (classes.map term).sum = 0 := by decide +kernel

def Unimodal (f : Nat → Nat) (last : Nat) : Prop :=
  ∃ m, m ≤ last ∧
    (∀ i j, i ≤ j → j ≤ m → f i ≤ f j) ∧
    (∀ i j, m ≤ i → i ≤ j → j ≤ last → f j ≤ f i)

theorem dip (f : Nat → Nat) (last a b c : Nat)
    (hab : a ≤ b) (hbc : b ≤ c) (hcl : c ≤ last)
    (h1 : f b < f a) (h2 : f b < f c) : ¬ Unimodal f last := by
  rintro ⟨m, _, hi, hd⟩
  by_cases h : b ≤ m
  · exact Nat.not_lt_of_ge (hi a b hab h) h1
  · exact Nat.not_lt_of_ge (hd b c (by omega) hbc hcl) h2

theorem width_four (f : Nat → Nat) (h2 : f 2 = 6) (h3 : f 3 = 5) (h4 : f 4 = 6) :
    ¬ Unimodal f 6 :=
  dip f 6 2 3 4 (by decide) (by decide) (by decide) (by omega) (by omega)

theorem width_six (f : Nat → Nat) (h0 : f 0 = 1)
    (h2 : f 2 = 0) (h9 : f 9 = 1) : ¬ Unimodal f 9 :=
  dip f 9 0 2 9 (by decide) (by decide) (by decide) (by omega) (by omega)

#print axioms cycle_types
#print axioms class_sizes
#print axioms characters
#print axioms contributions
#print axioms mass
#print axioms inner_product
#print axioms width_four
#print axioms width_six
end KroneckerCheck

