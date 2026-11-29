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
public import PatternPoset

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

private def toPP (π : Perm) : PatternPoset.Perm := ⟨π.len, π.perm⟩
private def fromPP (π : PatternPoset.Perm) : Perm := ⟨π.len, π.perm⟩

private def permEquiv : PatternPoset.Perm ≃ Perm where
  toFun := fromPP
  invFun := toPP
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

private theorem contains_iff (σ τ : PatternPoset.Perm) :
    Contains (fromPP σ) (fromPP τ) ↔ σ ≤ τ := by
  exact PatternPoset.le_iff_contains.symm

private theorem isAntichain_map (A : Finset PatternPoset.Perm) :
    IsAntichain (A.map permEquiv.toEmbedding) ↔ PatternPoset.IsAntichain A := by
  constructor
  · intro h x hx y hy hxy
    have h1 := h (fromPP x) (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
      (fromPP y) (Finset.mem_map.mpr ⟨y, hy, rfl⟩) ((contains_iff x y).mpr hxy)
    exact permEquiv.injective h1
  · intro h x hx y hy hxy
    rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
    exact congrArg fromPP (h a ha b hb ((contains_iff a b).mp hxy))

private theorem rankLevel_map (S : Finset PatternPoset.Perm) (r : ℕ) :
    (RankLevel (S.map permEquiv.toEmbedding) r).card = (PatternPoset.RankLevel S r).card := by
  have h : RankLevel (S.map permEquiv.toEmbedding) r =
      (PatternPoset.RankLevel S r).map permEquiv.toEmbedding := by
    ext x
    simp only [RankLevel, PatternPoset.RankLevel, Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hr⟩
      exact ⟨a, ⟨ha, hr⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hr⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, hr⟩
  rw [h, Finset.card_map]

private theorem image_len_map (S : Finset PatternPoset.Perm) :
    (S.map permEquiv.toEmbedding).image Perm.len = S.image PatternPoset.Perm.len := by
  ext r
  simp only [Finset.mem_image, Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨fromPP a, ⟨a, ha, rfl⟩, rfl⟩

private theorem largestRank_map (S : Finset PatternPoset.Perm) :
    largestRank (S.map permEquiv.toEmbedding) = PatternPoset.largestRank S := by
  unfold largestRank PatternPoset.largestRank
  rw [image_len_map]
  apply Finset.sup_congr rfl
  intro r _
  exact rankLevel_map S r

private theorem largestKRankSum_map (S : Finset PatternPoset.Perm) (k : ℕ) :
    largestKRankSum (S.map permEquiv.toEmbedding) k = PatternPoset.largestKRankSum S k := by
  unfold largestKRankSum PatternPoset.largestKRankSum
  rw [image_len_map]
  apply Finset.sup_congr rfl
  intro R _
  apply Finset.sum_congr rfl
  intro r _
  exact rankLevel_map S r

private theorem width_map (S : Finset PatternPoset.Perm) :
    width (S.map permEquiv.toEmbedding) = PatternPoset.width S := by
  classical
  apply Nat.le_antisymm
  · unfold width
    apply Finset.sup_le
    intro A hA
    rw [Finset.mem_filter, Finset.mem_powerset] at hA
    let B : Finset PatternPoset.Perm := A.map permEquiv.symm.toEmbedding
    have hAB : B.map permEquiv.toEmbedding = A := by
      ext x
      simp [B]
    have hsub : B ⊆ S := by
      intro b hb
      rcases Finset.mem_map.mp hb with ⟨a, ha, rfl⟩
      rcases Finset.mem_map.mp (hA.1 ha) with ⟨s, hs, hse⟩
      have : permEquiv.symm a = s := by rw [← hse]; exact permEquiv.symm_apply_apply s
      exact this ▸ hs
    have hanti : PatternPoset.IsAntichain B := (isAntichain_map B).mp (hAB.symm ▸ hA.2)
    have hcard : A.card = B.card := by rw [← hAB, Finset.card_map]
    rw [hcard]
    exact PatternPoset.card_le_width_of_antichain hsub hanti
  · apply PatternPoset.width_le_of_forall_antichain
    intro B hB hanti
    have hsub : B.map permEquiv.toEmbedding ⊆ S.map permEquiv.toEmbedding :=
      Finset.map_subset_map.mpr hB
    have hanti' : IsAntichain (B.map permEquiv.toEmbedding) := (isAntichain_map B).mpr hanti
    have hmem : B.map permEquiv.toEmbedding ∈
        (S.map permEquiv.toEmbedding).powerset.filter IsAntichain := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hsub, hanti'⟩
    have hle := Finset.le_sup (f := Finset.card) hmem
    simpa [width, Finset.card_map] using hle

private theorem isSperner_map (S : Finset PatternPoset.Perm) :
    IsSperner (S.map permEquiv.toEmbedding) ↔ PatternPoset.IsSperner S := by
  unfold IsSperner PatternPoset.IsSperner
  rw [width_map, largestRank_map]

private theorem isKSperner_map (S : Finset PatternPoset.Perm) (k : ℕ) :
    IsKSperner (S.map permEquiv.toEmbedding) k ↔ PatternPoset.IsKSperner S k := by
  constructor
  · intro h U ⟨A, hA, hU⟩
    have hcard := h (U.map permEquiv.toEmbedding)
      ⟨fun i => (A i).map permEquiv.toEmbedding,
       fun i => ⟨Finset.map_subset_map.mpr (hA i).1, (isAntichain_map (A i)).mpr (hA i).2⟩,
       fun x => by
         constructor
         · intro hx
           rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
           rcases (hU a).mp ha with ⟨i, hi⟩
           exact ⟨i, Finset.mem_map.mpr ⟨a, hi, rfl⟩⟩
         · rintro ⟨i, hi⟩
           rcases Finset.mem_map.mp hi with ⟨a, ha, rfl⟩
           exact Finset.mem_map.mpr ⟨a, (hU a).mpr ⟨i, ha⟩, rfl⟩⟩
    rwa [Finset.card_map, largestKRankSum_map] at hcard
  · intro h U ⟨A, hA, hU⟩
    let U₀ : Finset PatternPoset.Perm := U.map permEquiv.symm.toEmbedding
    let A₀ : Fin k → Finset PatternPoset.Perm := fun i => (A i).map permEquiv.symm.toEmbedding
    have hA₀_eq : ∀ i, (A₀ i).map permEquiv.toEmbedding = A i := fun i => by
      ext x; simp [A₀]
    have hcard := h U₀
      ⟨A₀,
       fun i =>
         ⟨by
            intro b hb
            rcases Finset.mem_map.mp hb with ⟨a, ha, rfl⟩
            rcases Finset.mem_map.mp ((hA i).1 ha) with ⟨s, hs, hse⟩
            have : permEquiv.symm a = s := by rw [← hse]; exact permEquiv.symm_apply_apply s
            exact this ▸ hs,
          (isAntichain_map (A₀ i)).mp ((hA₀_eq i).symm ▸ (hA i).2)⟩,
       fun b => by
         constructor
         · intro hb
           rcases Finset.mem_map.mp hb with ⟨a, ha, rfl⟩
           rcases (hU a).mp ha with ⟨i, hi⟩
           exact ⟨i, Finset.mem_map.mpr ⟨a, hi, rfl⟩⟩
         · rintro ⟨i, hi⟩
           rcases Finset.mem_map.mp hi with ⟨a, ha, rfl⟩
           exact Finset.mem_map.mpr ⟨a, (hU a).mpr ⟨i, ha⟩, rfl⟩⟩
    have hUcard : U.card = U₀.card := by simp [U₀]
    rw [hUcard, largestKRankSum_map]
    exact hcard

private theorem isStronglySperner_map (S : Finset PatternPoset.Perm) :
    IsStronglySperner (S.map permEquiv.toEmbedding) ↔ PatternPoset.IsStronglySperner S := by
  unfold IsStronglySperner PatternPoset.IsStronglySperner
  exact forall_congr' fun k => imp_congr_right fun _ => isKSperner_map S k

private theorem fromPP_sigma7_eq : fromPP PatternPoset.σ₇ = perm213 := by
  refine congrArg (Perm.mk 3) ?_
  ext ⟨i, hi⟩
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

private theorem fromPP_tau7_eq : fromPP PatternPoset.τ₇ = perm2574613 := by
  refine congrArg (Perm.mk 7) ?_
  ext ⟨i, hi⟩
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl

private theorem mem_interval7_map_iff (π : Perm) :
    π ∈ (PatternPoset.Interval PatternPoset.σ₇ PatternPoset.τ₇).map permEquiv.toEmbedding ↔
      Contains perm213 π ∧ Contains π perm2574613 := by
  rw [← fromPP_sigma7_eq, ← fromPP_tau7_eq, Finset.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rcases PatternPoset.mem_interval_iff.mp ha with ⟨h1, h2⟩
    exact ⟨(contains_iff _ _).mpr h1, (contains_iff _ _).mpr h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨toPP π, PatternPoset.mem_interval_iff.mpr ⟨?_, ?_⟩, rfl⟩
    · exact (contains_iff _ _).mp h1
    · exact (contains_iff _ _).mp h2

private theorem mem_downset_map_iff (τ₀ : PatternPoset.Perm) (π : Perm) :
    π ∈ (PatternPoset.Downset τ₀).map permEquiv.toEmbedding ↔ Contains π (fromPP τ₀) := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (contains_iff _ _).mpr (PatternPoset.mem_downset_iff.mp ha)
  · intro h
    exact ⟨toPP π, PatternPoset.mem_downset_iff.mpr ((contains_iff _ _).mp h), rfl⟩

private theorem isPatP_fromPP (x y z : ℕ) :
    IsPatP x y z (fromPP (PatternPoset.patP x y z)) :=
  ⟨rfl, fun _ => rfl⟩

private theorem isPatQ_fromPP (p q : ℕ) :
    IsPatQ p q (fromPP (PatternPoset.patQ p q)) :=
  ⟨rfl, fun _ => rfl⟩

private theorem isPatD_fromPP (l : ℕ) :
    IsPatD l (fromPP (PatternPoset.patD l)) :=
  ⟨rfl, fun _ => rfl⟩

private theorem eq_fromPP_of_isPatP {x y z : ℕ} {π : Perm} (h : IsPatP x y z π) :
    π = fromPP (PatternPoset.patP x y z) := by
  rcases π with ⟨n, e⟩
  rcases h with ⟨rfl, hval⟩
  congr 1
  exact Equiv.ext fun i => Fin.ext (hval i)

private theorem eq_fromPP_of_isPatQ {p q : ℕ} {π : Perm} (h : IsPatQ p q π) :
    π = fromPP (PatternPoset.patQ p q) := by
  rcases π with ⟨n, e⟩
  rcases h with ⟨rfl, hval⟩
  congr 1
  exact Equiv.ext fun i => Fin.ext (hval i)

private theorem eq_fromPP_of_isPatD {l : ℕ} {π : Perm} (h : IsPatD l π) :
    π = fromPP (PatternPoset.patD l) := by
  rcases π with ⟨n, e⟩
  rcases h with ⟨rfl, hval⟩
  congr 1
  exact Equiv.ext fun i => Fin.ext (hval i)

private theorem isTau_fromPP (k : ℕ) :
    IsTau k (fromPP (PatternPoset.tau k)) :=
  isPatP_fromPP (2 * k + 1) (2 * k + 1) (2 * k)

theorem mcnamara_steingrimsson_Q9_5_false :
    Contains perm213 perm2574613 ∧
      ∃ I : Finset Perm,
        (∀ π : Perm, π ∈ I ↔ Contains perm213 π ∧ Contains π perm2574613) ∧
        I.card = 19 ∧ largestRank I = 7 ∧ width I = 8 ∧ ¬ IsSperner I := by
  have _ := PatternPoset.mcnamara_steingrimsson_Q9_5_false
  refine ⟨by rw [← fromPP_sigma7_eq, ← fromPP_tau7_eq]; exact (contains_iff _ _).mpr PatternPoset.sigma7_le_tau7,
    (PatternPoset.Interval PatternPoset.σ₇ PatternPoset.τ₇).map permEquiv.toEmbedding,
    mem_interval7_map_iff, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_map, PatternPoset.interval7_card]
  · rw [largestRank_map, PatternPoset.interval7_largestRank]
  · rw [width_map, PatternPoset.interval7_width]
  · rw [isSperner_map]
    exact PatternPoset.not_sperner_interval7

theorem isStronglySperner_isSperner (S : Finset Perm) :
    IsStronglySperner S → IsSperner S := by
  let S₀ : Finset PatternPoset.Perm := S.map permEquiv.symm.toEmbedding
  have hS : S₀.map permEquiv.toEmbedding = S := by
    ext x; simp [S₀]
  rw [← hS, isStronglySperner_map, isSperner_map]
  exact PatternPoset.IsStronglySperner.isSperner

theorem mcnamara_steingrimsson_Q9_5_strongly_sperner_false :
    Contains perm213 perm2574613 ∧
      ∃ I : Finset Perm,
        (∀ π : Perm, π ∈ I ↔ Contains perm213 π ∧ Contains π perm2574613) ∧
        ¬ IsSperner I ∧ ¬ IsStronglySperner I := by
  have _ := PatternPoset.mcnamara_steingrimsson_Q9_5_strongly_sperner_false
  refine ⟨by rw [← fromPP_sigma7_eq, ← fromPP_tau7_eq]; exact (contains_iff _ _).mpr PatternPoset.sigma7_le_tau7,
    (PatternPoset.Interval PatternPoset.σ₇ PatternPoset.τ₇).map permEquiv.toEmbedding,
    mem_interval7_map_iff, ?_, ?_⟩
  · rw [isSperner_map]
    exact PatternPoset.not_sperner_interval7
  · rw [isStronglySperner_map]
    exact PatternPoset.not_stronglySperner_interval7

theorem interval7_rank_sizes :
    ∃ I : Finset Perm,
      (∀ π : Perm, π ∈ I ↔ Contains perm213 π ∧ Contains π perm2574613) ∧
      (RankLevel I 3).card = 1 ∧
      (RankLevel I 4).card = 3 ∧
      (RankLevel I 5).card = 7 ∧
      (RankLevel I 6).card = 7 ∧
      (RankLevel I 7).card = 1 ∧
      ∀ r : ℕ, r ≠ 3 → r ≠ 4 → r ≠ 5 → r ≠ 6 → r ≠ 7 → (RankLevel I r).card = 0 := by
  have hr := PatternPoset.interval7_rank_sizes
  refine ⟨(PatternPoset.Interval PatternPoset.σ₇ PatternPoset.τ₇).map permEquiv.toEmbedding,
    mem_interval7_map_iff, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rankLevel_map]; exact hr.1
  · rw [rankLevel_map]; exact hr.2.1
  · rw [rankLevel_map]; exact hr.2.2.1
  · rw [rankLevel_map]; exact hr.2.2.2.1
  · rw [rankLevel_map]; exact hr.2.2.2.2.1
  · intro r h3 h4 h5 h6 h7
    rw [rankLevel_map]
    exact hr.2.2.2.2.2 r h3 h4 h5 h6 h7

theorem interval7_width :
    ∃ I : Finset Perm,
      (∀ π : Perm, π ∈ I ↔ Contains perm213 π ∧ Contains π perm2574613) ∧
      width I = 8 := by
  refine ⟨(PatternPoset.Interval PatternPoset.σ₇ PatternPoset.τ₇).map permEquiv.toEmbedding,
    mem_interval7_map_iff, ?_⟩
  rw [width_map, PatternPoset.interval7_width]

theorem downset_tau_classify (k : ℕ) :
    ∃ τ : Perm, IsTau k τ ∧
      ∀ π : Perm, Contains π τ ↔
        (∃ x y z : ℕ, x ≤ 2 * k + 1 ∧ y ≤ 2 * k + 1 ∧ z ≤ 2 * k ∧ 1 ≤ x + y ∧
          IsPatP x y z π) ∨
        (∃ p q : ℕ, 1 ≤ p ∧
          ((p ≤ 2 * k + 1 ∧ q ≤ 4 * k + 1) ∨ (p ≤ 4 * k + 2 ∧ q ≤ 2 * k)) ∧
          IsPatQ p q π) ∨
        (∃ l : ℕ, l ≤ 6 * k + 2 ∧ IsPatD l π) := by
  refine ⟨fromPP (PatternPoset.tau k), isTau_fromPP k, ?_⟩
  intro π
  constructor
  · intro hπ
    have hle : toPP π ≤ PatternPoset.tau k := (contains_iff (toPP π) (PatternPoset.tau k)).mp hπ
    rcases PatternPoset.downset_tau_classify hle with
      ⟨x, y, z, hx, hy, hz, hxy, heq⟩ | ⟨p, q, hp, hbounds, heq⟩ | ⟨l, hl, heq⟩
    · left
      refine ⟨x, y, z, hx, hy, hz, hxy, ?_⟩
      have hpi : π = fromPP (PatternPoset.patP x y z) := congrArg fromPP heq
      rw [hpi]
      exact isPatP_fromPP x y z
    · right; left
      refine ⟨p, q, hp, hbounds, ?_⟩
      have hpi : π = fromPP (PatternPoset.patQ p q) := congrArg fromPP heq
      rw [hpi]
      exact isPatQ_fromPP p q
    · right; right
      refine ⟨l, hl, ?_⟩
      have hpi : π = fromPP (PatternPoset.patD l) := congrArg fromPP heq
      rw [hpi]
      exact isPatD_fromPP l
  · rintro (⟨x, y, z, hx, hy, hz, _, hpat⟩ | ⟨p, q, _, hbounds, hpat⟩ | ⟨l, hl, hpat⟩)
    · rw [eq_fromPP_of_isPatP hpat]
      exact (contains_iff _ _).mpr (PatternPoset.patP_le_tau hx hy hz)
    · rw [eq_fromPP_of_isPatQ hpat]
      exact (contains_iff _ _).mpr (PatternPoset.patQ_le_tau hbounds)
    · rw [eq_fromPP_of_isPatD hpat]
      exact (contains_iff _ _).mpr (PatternPoset.patD_le_tau hl)

theorem boxSlice_card (k t : ℕ) (ht : t ≤ k) :
    (boxSlice k (3 * k + 1 + t)).card = 3 * k ^ 2 + 5 * k + 2 - t ^ 2 :=
  PatternPoset.boxSlice_card k t ht

theorem family_width (k : ℕ) (hk : 1 ≤ k) :
    ∃ τ : Perm, IsTau k τ ∧
      ∃ D : Finset Perm,
        (∀ π : Perm, π ∈ D ↔ Contains π τ) ∧
        width D = 3 * k ^ 2 + 9 * k + 5 := by
  refine ⟨fromPP (PatternPoset.tau k), isTau_fromPP k,
    (PatternPoset.Downset (PatternPoset.tau k)).map permEquiv.toEmbedding,
    mem_downset_map_iff (PatternPoset.tau k), ?_⟩
  rw [width_map, PatternPoset.family_width k hk]

theorem family_largestRank (k : ℕ) (hk : 1 ≤ k) :
    ∃ τ : Perm, IsTau k τ ∧
      ∃ D : Finset Perm,
        (∀ π : Perm, π ∈ D ↔ Contains π τ) ∧
        largestRank D = 3 * k ^ 2 + 8 * k + 5 := by
  refine ⟨fromPP (PatternPoset.tau k), isTau_fromPP k,
    (PatternPoset.Downset (PatternPoset.tau k)).map permEquiv.toEmbedding,
    mem_downset_map_iff (PatternPoset.tau k), ?_⟩
  rw [largestRank_map, PatternPoset.family_largestRank k hk]

theorem family_exact_deficiency (k : ℕ) (hk : 1 ≤ k) :
    ∃ τ : Perm, IsTau k τ ∧
      ∃ D : Finset Perm,
        (∀ π : Perm, π ∈ D ↔ Contains π τ) ∧
        width D = largestRank D + k ∧ ¬ IsSperner D ∧ ¬ IsStronglySperner D := by
  refine ⟨fromPP (PatternPoset.tau k), isTau_fromPP k,
    (PatternPoset.Downset (PatternPoset.tau k)).map permEquiv.toEmbedding,
    mem_downset_map_iff (PatternPoset.tau k), ?_, ?_, ?_⟩
  · rw [width_map, largestRank_map, PatternPoset.family_exact_deficiency k hk]
  · rw [isSperner_map]
    exact PatternPoset.family_not_sperner k hk
  · rw [isStronglySperner_map]
    exact PatternPoset.family_not_stronglySperner k hk

theorem downset_exact_deficiency (k : ℕ) (hk : 1 ≤ k) :
    ∃ τ : Perm, ∃ D : Finset Perm,
      (∀ π : Perm, π ∈ D ↔ Contains π τ) ∧
      width D = largestRank D + k ∧ ¬ IsSperner D := by
  refine ⟨fromPP (PatternPoset.tau k),
    (PatternPoset.Downset (PatternPoset.tau k)).map permEquiv.toEmbedding,
    mem_downset_map_iff (PatternPoset.tau k), ?_, ?_⟩
  · rw [width_map, largestRank_map, PatternPoset.family_exact_deficiency k hk]
  · rw [isSperner_map]
    exact PatternPoset.family_not_sperner k hk

end PatternPosetChallenge
