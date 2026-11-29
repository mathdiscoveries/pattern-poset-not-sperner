/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.Hom.Basic

/-!
# Palomar Challenge: Non-Sperner Intervals and Unbounded Deficiency in the Permutation Pattern Poset

Compares all 8 Lean-formalized main results of the companion paper — refuting
both the Sperner and strongly Sperner parts of McNamara and Steingrímsson's
Question 9.5 (2015) via the explicit 19-element closed interval
`[213, 2574613]` (`[perm213, perm2574613]`) of rank sizes `(1, 3, 7, 7, 1)`,
largest rank size 7, and exact width 8, classifying the principal downset
`D(τ_k)` of the length-`(6k+4)` two-leader permutation `τ_k`, proving the 3D
box slice formula `|B_k(3k+1+t)| = 3k^2 + 5k + 2 - t^2`, and establishing
exact width `3k^2 + 9k + 5`, largest rank `3k^2 + 8k + 5`, and exact Sperner
deficiency `k` (hence neither Sperner nor strongly Sperner) for every `k ≥ 1`.
-/

@[expose] public section

namespace PatternPosetChallenge

structure Perm where
  len : ℕ
  perm : Equiv.Perm (Fin len)

def Contains (σ τ : Perm) : Prop :=
  ∃ f : Fin σ.len ↪o Fin τ.len,
    ∀ i j : Fin σ.len, σ.perm i < σ.perm j ↔ τ.perm (f i) < τ.perm (f j)

def IsAntichain (A : Finset Perm) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, Contains x y → x = y

def RankLevel (S : Finset Perm) (r : ℕ) : Finset Perm :=
  S.filter (fun π => π.len = r)

def largestRank (S : Finset Perm) : ℕ :=
  (S.image Perm.len).sup (fun r => (RankLevel S r).card)

noncomputable def width (S : Finset Perm) : ℕ :=
  letI := Classical.decPred IsAntichain
  (S.powerset.filter IsAntichain).sup Finset.card

def IsSperner (S : Finset Perm) : Prop :=
  width S = largestRank S

/-- Sum of the `k` largest rank sizes of `S` (equivalently, maximum sum of at most `k`
distinct rank-level cardinalities of `S`). -/
def largestKRankSum (S : Finset Perm) (k : ℕ) : ℕ :=
  ((S.image Perm.len).powerset.filter (fun R => R.card ≤ k)).sup
    (fun R => Finset.sum R (fun r => (RankLevel S r).card))

/-- A finite subset `S` of the permutation pattern poset is **`k`-Sperner** if every union
of `k` antichains in `S` has cardinality at most `largestKRankSum S k`. -/
def IsKSperner (S : Finset Perm) (k : ℕ) : Prop :=
  ∀ U : Finset Perm,
    (∃ A : Fin k → Finset Perm,
      (∀ i : Fin k, A i ⊆ S ∧ IsAntichain (A i)) ∧
      (∀ x : Perm, x ∈ U ↔ ∃ i : Fin k, x ∈ A i)) →
    U.card ≤ largestKRankSum S k

/-- A finite subset `S` of the permutation pattern poset is **strongly Sperner** if it is
`k`-Sperner for every `k ≥ 1`. -/
def IsStronglySperner (S : Finset Perm) : Prop :=
  ∀ k : ℕ, 1 ≤ k → IsKSperner S k

/-- The 3D integer box `[0, 2k+1] × [0, 2k+1] × [0, 2k]`. -/
def boxFinset (k : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (2 * k + 2)) ×ˢ
    ((Finset.range (2 * k + 2)) ×ˢ (Finset.range (2 * k + 1)))

/-- The slice of `boxFinset k` of triples with coordinate sum `s`. -/
def boxSlice (k s : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (boxFinset k).filter (fun t => t.1 + t.2.1 + t.2.2 = s)

/-- Entry value formula (0-indexed) for the two-leader pattern `P(x, y, z)` at position `i`. -/
def patPVal (x y z i : ℕ) : ℕ :=
  if i = 0 then y + z + 1
  else if i = 1 then z
  else if i < x + 2 then x + y + z + 3 - i
  else if i < x + y + 2 then x + y + z + 2 - i
  else x + y + z + 1 - i

/-- Entry value formula (0-indexed) for the one-leader pattern `Q(p, q)` at position `i`. -/
def patQVal (p q i : ℕ) : ℕ :=
  if i = 0 then q
  else if i < p + 1 then p + q + 1 - i
  else p + q - i

/-- Predicate characterizing the two-leader pattern `P(x, y, z)` of length `x + y + z + 2`. -/
def IsPatP (x y z : ℕ) (π : Perm) : Prop :=
  π.len = x + y + z + 2 ∧ ∀ i : Fin π.len, (π.perm i).val = patPVal x y z i.val

/-- Predicate characterizing the one-leader pattern `Q(p, q)` of length `p + q + 1`. -/
def IsPatQ (p q : ℕ) (π : Perm) : Prop :=
  π.len = p + q + 1 ∧ ∀ i : Fin π.len, (π.perm i).val = patQVal p q i.val

/-- Predicate characterizing the strictly decreasing pattern `D(l)` of length `l`. -/
def IsPatD (l : ℕ) (π : Perm) : Prop :=
  π.len = l ∧ ∀ i : Fin π.len, (π.perm i).val = l - 1 - i.val

/-- Predicate characterizing the length-`(6k + 4)` two-leader permutation
`τ_k = P(2k + 1, 2k + 1, 2k)` (first entry `4k + 2`, second entry `2k`,
remaining entries strictly decreasing, 0-indexed). -/
def IsTau (k : ℕ) (π : Perm) : Prop :=
  IsPatP (2 * k + 1) (2 * k + 1) (2 * k) π

/-- The length-3 permutation `213` (0-indexed: `0 ↦ 1, 1 ↦ 0, 2 ↦ 2`). -/
def perm213 : Perm :=
  ⟨3,
    ⟨fun | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 2,
     fun | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 2,
     fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl,
     fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl⟩⟩

/-- The length-7 permutation `2574613`
(0-indexed: `0 ↦ 1, 1 ↦ 4, 2 ↦ 6, 3 ↦ 3, 4 ↦ 5, 5 ↦ 0, 6 ↦ 2`). -/
def perm2574613 : Perm :=
  ⟨7,
    ⟨fun
      | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 6 | ⟨3, _⟩ => 3
      | ⟨4, _⟩ => 5 | ⟨5, _⟩ => 0 | ⟨6, _⟩ => 2,
     fun
      | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 6 | ⟨3, _⟩ => 3
      | ⟨4, _⟩ => 1 | ⟨5, _⟩ => 4 | ⟨6, _⟩ => 2,
     fun
      | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
      | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl,
     fun
      | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
      | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl⟩⟩

/-- Refutation of McNamara–Steingrímsson Question 9.5 (Corollary 1, Sperner part):
the explicit closed interval `[213, 2574613]` in the permutation pattern poset has
19 elements, largest rank size 7, and width 8 (hence is not Sperner). -/
theorem mcnamara_steingrimsson_Q9_5_false :
    Contains perm213 perm2574613 ∧
      ∃ I : Finset Perm,
        (∀ π : Perm, π ∈ I ↔ Contains perm213 π ∧ Contains π perm2574613) ∧
        I.card = 19 ∧ largestRank I = 7 ∧ width I = 8 ∧ ¬ IsSperner I := by
  sorry

/-- Every strongly Sperner finite subset of the permutation pattern poset is Sperner. -/
theorem isStronglySperner_isSperner (S : Finset Perm) :
    IsStronglySperner S → IsSperner S := by
  sorry

/-- Refutation of both the Sperner and strongly Sperner parts of McNamara–Steingrímsson
Question 9.5 (Corollary 1): the closed interval `[213, 2574613]` is neither Sperner
nor strongly Sperner. -/
theorem mcnamara_steingrimsson_Q9_5_strongly_sperner_false :
    Contains perm213 perm2574613 ∧
      ∃ I : Finset Perm,
        (∀ π : Perm, π ∈ I ↔ Contains perm213 π ∧ Contains π perm2574613) ∧
        ¬ IsSperner I ∧ ¬ IsStronglySperner I := by
  sorry

/-- Proposition 2: exact rank-level sizes `(1, 3, 7, 7, 1)` on ranks `3..7` and `0`
elsewhere for the closed interval `[213, 2574613]`. -/
theorem interval7_rank_sizes :
    ∃ I : Finset Perm,
      (∀ π : Perm, π ∈ I ↔ Contains perm213 π ∧ Contains π perm2574613) ∧
      (RankLevel I 3).card = 1 ∧
      (RankLevel I 4).card = 3 ∧
      (RankLevel I 5).card = 7 ∧
      (RankLevel I 6).card = 7 ∧
      (RankLevel I 7).card = 1 ∧
      ∀ r : ℕ, r ≠ 3 → r ≠ 4 → r ≠ 5 → r ≠ 6 → r ≠ 7 → (RankLevel I r).card = 0 := by
  sorry

/-- Theorem 3: exact width `w([213, 2574613]) = 8`. -/
theorem interval7_width :
    ∃ I : Finset Perm,
      (∀ π : Perm, π ∈ I ↔ Contains perm213 π ∧ Contains π perm2574613) ∧
      width I = 8 := by
  sorry

/-- Theorem 4: complete bi-directional classification of the principal downset `D(τ_k)`
(`k ≥ 0`): a pattern `π` satisfies `π ≤ τ_k` if and only if it belongs to the valley
family `P(x, y, z)`, the one-leader valley-free family `Q(p, q)`, or the strictly
decreasing family `D(l)` within the stated parameter bounds. -/
theorem downset_tau_classify (k : ℕ) :
    ∃ τ : Perm, IsTau k τ ∧
      ∀ π : Perm, Contains π τ ↔
        (∃ x y z : ℕ, x ≤ 2 * k + 1 ∧ y ≤ 2 * k + 1 ∧ z ≤ 2 * k ∧ 1 ≤ x + y ∧
          IsPatP x y z π) ∨
        (∃ p q : ℕ, 1 ≤ p ∧
          ((p ≤ 2 * k + 1 ∧ q ≤ 4 * k + 1) ∨ (p ≤ 4 * k + 2 ∧ q ≤ 2 * k)) ∧
          IsPatQ p q π) ∨
        (∃ l : ℕ, l ≤ 6 * k + 2 ∧ IsPatD l π) := by
  sorry

/-- Proposition 5: exact 3D box slice cardinality formula
`|B_k(3k + 1 + t)| = 3k^2 + 5k + 2 - t^2` for `k ≥ 0` and `0 ≤ t ≤ k`. -/
theorem boxSlice_card (k t : ℕ) (ht : t ≤ k) :
    (boxSlice k (3 * k + 1 + t)).card = 3 * k ^ 2 + 5 * k + 2 - t ^ 2 := by
  sorry

/-- Proposition 6: exact width `w(D(τ_k)) = 3k^2 + 9k + 5` for every `k ≥ 1`. -/
theorem family_width (k : ℕ) (hk : 1 ≤ k) :
    ∃ τ : Perm, IsTau k τ ∧
      ∃ D : Finset Perm,
        (∀ π : Perm, π ∈ D ↔ Contains π τ) ∧
        width D = 3 * k ^ 2 + 9 * k + 5 := by
  sorry

/-- Proposition 7: exact largest rank size `R(D(τ_k)) = 3k^2 + 8k + 5` for every `k ≥ 1`. -/
theorem family_largestRank (k : ℕ) (hk : 1 ≤ k) :
    ∃ τ : Perm, IsTau k τ ∧
      ∃ D : Finset Perm,
        (∀ π : Perm, π ∈ D ↔ Contains π τ) ∧
        largestRank D = 3 * k ^ 2 + 8 * k + 5 := by
  sorry

/-- Theorem 8: for every `k ≥ 1`, the named principal downset `D(τ_k) = [∅, τ_k]`
has exact Sperner deficiency `w(D(τ_k)) = R(D(τ_k)) + k` and is neither Sperner
nor strongly Sperner. -/
theorem family_exact_deficiency (k : ℕ) (hk : 1 ≤ k) :
    ∃ τ : Perm, IsTau k τ ∧
      ∃ D : Finset Perm,
        (∀ π : Perm, π ∈ D ↔ Contains π τ) ∧
        width D = largestRank D + k ∧ ¬ IsSperner D ∧ ¬ IsStronglySperner D := by
  sorry

/-- For every `k ≥ 1`, there exists a permutation `τ` whose principal downset
`[∅, τ]` has width exceeding its largest rank size by exactly `k`. -/
theorem downset_exact_deficiency (k : ℕ) (hk : 1 ≤ k) :
    ∃ τ : Perm, ∃ D : Finset Perm,
      (∀ π : Perm, π ∈ D ↔ Contains π τ) ∧
      width D = largestRank D + k ∧ ¬ IsSperner D := by
  sorry

end PatternPosetChallenge
