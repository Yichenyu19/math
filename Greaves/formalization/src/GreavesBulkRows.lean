import GreavesBulkCore

/-! Serialize the rounded natural-number multiplicities as actual row
lists, preserving indexed duplicates and every divisor count. -/

noncomputable section
namespace GreavesBulk

open Finset
open scoped BigOperators

variable {γ : Type*} {G : Finset ℕ}

def bulkRows (u : γ → ↥G → ℕ) (g : γ) : List ℕ :=
  (univ : Finset ↥G).toList.flatMap (fun n => List.replicate (u g n) n.val)

/-- Every row of the rounded list really was a retained column. -/
theorem bulkRows_mem (u : γ → ↥G → ℕ) (g : γ) {n : ℕ} (hn : n ∈ bulkRows u g) : n ∈ G := by
  obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hn
  have h := (List.mem_replicate.mp hr).2
  exact h.symm ▸ r.property

/-- The finite natural count is exactly the count in the concrete list;
source column values can appear more than once. -/
theorem bulkRows_count (u : γ → ↥G → ℕ) (g : γ) (d : ℕ) :
    (bulkRows u g).countP (fun n => decide (d ∣ n)) = countIn u g d := by
  classical
  simp [bulkRows, countIn, List.countP_flatMap, List.countP_replicate, Function.comp_def]

variable [Fintype γ]

def allBulkRows (u : γ → ↥G → ℕ) : List ℕ :=
  (univ : Finset γ).toList.flatMap (bulkRows u)

/-- Thus the joint bound applies directly to the single list containing all
bulk rows of the same threshold, not to a surrogate weighted sum. -/
theorem allBulkRows_count (u : γ → ↥G → ℕ) (d : ℕ) :
    (allBulkRows u).countP (fun n => decide (d ∣ n)) = ∑ g, countIn u g d := by
  classical
  simp [allBulkRows, List.countP_flatMap, Function.comp_def, bulkRows_count]

#print axioms bulkRows_mem
#print axioms bulkRows_count
#print axioms allBulkRows_count
end GreavesBulk
