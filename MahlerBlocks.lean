import Mathlib

/-!
# Small Mahler measure and the degree of the splitting field

Lean 4 / Mathlib companion to the paper of this title. Run in a Mathlib project
with the toolchain pinned by that project:

    lake env lean MahlerBlocks.lean

Scope of the formalization
--------------------------
* The main finite argument is 'finiteConclusion'. It starts at the alternating
  block structure of Section 6 and the independence of triples from Section 4.
  'AlternatingAction.toBlockData' constructs the certificate needed there.
* 'paperTheoremOne' transfers this argument to the real logarithmic scale.
  'subfactorialGap' gives the conditional uniform gap for all real ε > 0,
  using Mathlib's polynomial Northcott theorem for bounded degrees.
* 'fullIndependence' proves the extra two-sign assertion of Section 7.
* No implication asserting the full factorial endpoint is claimed here.

In particular these proofs DO NOT derive the height inequality of Amoroso and
David, the classification of finite simple groups, or the construction of the
block data from a polynomial. See 'StructuralInput' near the end. The commands
at the bottom list the kernel axioms. Read the theorem parameters as well.
The file is intended for checking against Mathlib and has not been
run through a Lean compiler in the environment that produced it.
-/

namespace MahlerBlocks

open Finset
open scoped BigOperators

noncomputable section

/-! ## 1. The degree estimate, in natural numbers -/

/-- Bound the product of k consecutive factors by a common upper bound. -/
theorem factorialSegment (m u k : ℕ) (h : m + k ≤ u) :
    Nat.factorial (m + k) ≤ Nat.factorial m * u ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      Nat.factorial (m + Nat.succ k) =
          Nat.factorial (m + k) * (m + k + 1) := by
            rw [Nat.add_succ, Nat.factorial_succ, Nat.mul_comm]
      _ ≤ Nat.factorial m * u ^ k * u :=
        Nat.mul_le_mul (ih (by omega)) (by omega)
      _ = Nat.factorial m * u ^ (k + 1) := by
        rw [pow_succ, Nat.mul_assoc]

/-- The multinomial bound (bt)! ≤ t^(bt) (b!)^t, without Stirling's formula. -/
theorem factorialBlocks (b t : ℕ) :
    Nat.factorial (b * t) ≤ t ^ (b * t) * (Nat.factorial b) ^ t := by
  induction b with
  | zero => simp
  | succ b ih =>
    calc
      Nat.factorial (Nat.succ b * t) = Nat.factorial (b * t + t) := by
        rw [Nat.succ_mul]
      _ ≤ Nat.factorial (b * t) * (Nat.succ b * t) ^ t :=
        factorialSegment (b * t) (Nat.succ b * t) t (by simp [Nat.succ_mul])
      _ ≤ (t ^ (b * t) * (Nat.factorial b) ^ t) * (Nat.succ b * t) ^ t :=
        Nat.mul_le_mul_right _ ih
      _ = t ^ (Nat.succ b * t) * (Nat.factorial (Nat.succ b)) ^ t := by
        rw [Nat.factorial_succ, mul_pow (Nat.succ b) t t,
            mul_pow (Nat.succ b) (Nat.factorial b) t, Nat.succ_mul, pow_add] <;> ring

theorem factorialEven (b : ℕ) (hb : 2 ≤ b) :
    Nat.factorial b = 2 * (Nat.factorial b / 2) := by
  have evenAux : ∀ n : ℕ, ∃ a : ℕ, Nat.factorial (n + 2) = 2 * a := by
    intro n
    induction n with
    | zero => exact ⟨1, rfl⟩
    | succ n ih =>
      obtain ⟨a, ha⟩ := ih
      refine ⟨(n + 2 + 1) * a, ?_⟩
      change Nat.factorial ((n + 2) + 1) = _
      rw [Nat.factorial_succ, ha]
      ring
  obtain ⟨a, ha⟩ := evenAux (b - 2)
  rw [Nat.sub_add_cancel hb] at ha
  omega

/-- A_b^t has order (b!/2)^t. The index cost of the blocks is at most (2t)^d. -/
theorem factorialDefect (b t : ℕ) (hb : 2 ≤ b) :
    Nat.factorial (b * t) ≤ (2 * t) ^ (b * t) * (Nat.factorial b / 2) ^ t := by
  have ht : t ≤ b * t := by
    simpa using Nat.mul_le_mul_right t (show 1 ≤ b by omega)
  have hp : (2 : ℕ) ^ t ≤ 2 ^ (b * t) :=
    pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) ht
  calc
    Nat.factorial (b * t) ≤ t ^ (b * t) * (Nat.factorial b) ^ t :=
      factorialBlocks b t
    _ = t ^ (b * t) * (2 * (Nat.factorial b / 2)) ^ t :=
      congrArg (fun z : ℕ => t ^ (b * t) * z ^ t) (factorialEven b hb)
    _ = 2 ^ t * (t ^ (b * t) * (Nat.factorial b / 2) ^ t) := by
      rw [mul_pow] <;> ring
    _ ≤ 2 ^ (b * t) * (t ^ (b * t) * (Nat.factorial b / 2) ^ t) :=
      Nat.mul_le_mul_right _ hp
    _ = (2 * t) ^ (b * t) * (Nat.factorial b / 2) ^ t := by
      rw [mul_pow] <;> ring

/-- A division-free bound, valid already for finite d. The splitting degree is 2N. -/
theorem degreeBound {b t d N : ℕ} (hb : 2 ≤ b) (hd : 0 < d)
    (hsize : d = b * t) (horder : (Nat.factorial b / 2) ^ t ≤ 2 * N) :
    Nat.factorial d ≤ (4 * t) ^ d * N := by
  have htwo : (2 : ℕ) ≤ 2 ^ d := by
    simpa using pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) (show 1 ≤ d from hd)
  calc
    Nat.factorial d ≤ (2 * t) ^ d * (Nat.factorial b / 2) ^ t := by
      rw [hsize]
      exact factorialDefect b t hb
    _ ≤ (2 * t) ^ d * (2 * N) := Nat.mul_le_mul_left _ horder
    _ ≤ (2 * t) ^ d * (2 ^ d * N) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ htwo)
    _ = (4 * t) ^ d * N := by
      rw [show 4 * t = (2 * t) * 2 by ring, mul_pow (2 * t) 2 d, Nat.mul_assoc]

/-! ## 2. The signed action on multiplicative relations

A family a is indexed by the d reciprocal pairs. The group M can be the
nonzero complex numbers or any commutative group of units.
-/

section Relations
variable {M : Type*} [CommGroup M] {d : ℕ}

/-- An exact relation suffices here. Independence modulo torsion in the
paper is stronger than the hypothesis used below. -/
def Relation (a : Fin d → M) (z : Fin d → ℤ) : Prop :=
  (∏ i, a i ^ z i) = 1

/-- No nonzero relation supported on at most three labels. -/
def IndependentTriples (a : Fin d → M) : Prop :=
  ∀ (z : Fin d → ℤ) (S : Finset (Fin d)), S.card ≤ 3 →
    (∀ i, i ∉ S → z i = 0) → Relation a z → ∀ i, z i = 0

/-- An actual action on the elements of M. The permutation moves the index
and the Boolean flag describes inversion. It suffices to have a homomorphism. -/
structure SignedAction (a : Fin d → M) where
  perm : Equiv.Perm (Fin d)
  flip : Fin d → Bool
  act : M →* M
  onRoots : ∀ i, act (a i) = if flip i = true then (a (perm i))⁻¹ else a (perm i)

variable {a : Fin d → M}

def SignedAction.push (g : SignedAction a) (z : Fin d → ℤ) (j : Fin d) : ℤ :=
  let i := g.perm.symm j
  if g.flip i = true then -z i else z i

theorem SignedAction.push_at (g : SignedAction a) (z : Fin d → ℤ) (i : Fin d) :
    g.push z (g.perm i) = if g.flip i = true then -z i else z i := by
  simp [SignedAction.push]

theorem SignedAction.push_relation (g : SignedAction a) {z : Fin d → ℤ}
    (hz : Relation a z) : Relation a (g.push z) := by
  unfold Relation at hz ⊢
  calc
    (∏ j, a j ^ g.push z j) = ∏ i, a (g.perm i) ^ g.push z (g.perm i) :=
      (Equiv.prod_comp g.perm (fun j => a j ^ g.push z j)).symm
    _ = ∏ i, g.act (a i ^ z i) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [g.push_at, map_zpow, g.onRoots]
      by_cases hi : g.flip i = true
      · simp [hi, zpow_neg, inv_zpow]
      · simp [hi]
    _ = g.act (∏ i, a i ^ z i) := (map_prod g.act _ _).symm
    _ = 1 := by rw [hz, map_one]

theorem relation_sub {x y : Fin d → ℤ} (hx : Relation a x)
    (hy : Relation a y) : Relation a (fun i => x i - y i) := by
  unfold Relation at *
  simp only [zpow_sub, ← div_eq_mul_inv, Finset.prod_div_distrib, hx, hy, div_one]

/-- Fixing both roots outside a set is stronger than fixing only their labels. -/
def SignedAction.off (g : SignedAction a) (S : Finset (Fin d)) : Prop :=
  ∀ i, i ∉ S → g.perm i = i ∧ g.flip i = false

/-- The short-support subtraction step of Section 6. -/
theorem unchanged (hi : IndependentTriples a) (g : SignedAction a)
    (S : Finset (Fin d)) (hs : S.card ≤ 3) (hoff : g.off S)
    {z : Fin d → ℤ} (hz : Relation a z) (i : Fin d) :
    g.push z i = z i := by
  have small : ∀ j, j ∉ S → g.push z j - z j = 0 := by
    intro j hj
    obtain ⟨hp, hf⟩ := hoff j hj
    have he := g.push_at z j
    rw [hp, hf] at he
    exact sub_eq_zero.mpr (by simpa using he)
  exact sub_eq_zero.mp
    (hi _ S hs small (relation_sub (g.push_relation hz) hz) i)

/-- A signed permutation that moves i to j and fixes all but at most three
pairs pointwise transports nonzero coefficients. -/
def LocalMove (a : Fin d → M) (i j : Fin d) : Prop :=
  ∃ (g : SignedAction a) (S : Finset (Fin d)),
    S.card ≤ 3 ∧ g.off S ∧ g.perm i = j

theorem coefficient_sign (hi : IndependentTriples a) {z : Fin d → ℤ}
    (hz : Relation a z) {i j : Fin d} (h : LocalMove a i j) :
    z j = z i ∨ z j = -z i := by
  obtain ⟨g, S, hs, hoff, rfl⟩ := h
  have he := (unchanged hi g S hs hoff hz (g.perm i)).symm.trans (g.push_at z i)
  by_cases hf : g.flip i = true
  · exact Or.inr (by simpa [hf] using he)
  · exact Or.inl (by simpa [hf] using he)

/-- Section 7. It suffices that every index is flipped in one action
supported on at most two indices, with no permutation at that index. -/
theorem fullIndependence (hi : IndependentTriples a)
    (flips : ∀ i, ∃ (g : SignedAction a) (S : Finset (Fin d)),
      S.card ≤ 2 ∧ g.off S ∧ g.perm i = i ∧ g.flip i = true)
    (z : Fin d → ℤ) (hz : Relation a z) : ∀ i, z i = 0 := by
  intro i
  obtain ⟨g, S, hs, hoff, hp, hf⟩ := flips i
  have he := g.push_at z i
  rw [hp, hf] at he
  have hneg : g.push z i = -z i := by simpa using he
  have heq := unchanged hi g S (by omega) hoff hz i
  omega


/-- A lift of a permutation fixing an index may still invert its root.
Squaring ensures that both roots there are fixed. -/
def SignedAction.square (g : SignedAction a) : SignedAction a where
  perm := g.perm.trans g.perm
  flip := fun i => Bool.xor (g.flip i) (g.flip (g.perm i))
  act := g.act.comp g.act
  onRoots := by
    intro i
    change g.act (g.act (a i)) =
      if Bool.xor (g.flip i) (g.flip (g.perm i)) = true
      then (a (g.perm (g.perm i)))⁻¹ else a (g.perm (g.perm i))
    rw [g.onRoots i]
    cases hi : g.flip i <;> cases hj : g.flip (g.perm i) <;>
      simp [g.onRoots, hj, Bool.xor]

theorem squareMove (g : SignedAction a) (S : Finset (Fin d))
    (hs : S.card ≤ 3) (hp : ∀ j, j ∉ S → g.perm j = j) (i : Fin d) :
    LocalMove a i (g.perm (g.perm i)) := by
  refine ⟨g.square, S, hs, ?_, rfl⟩
  intro j hj
  have e := hp j hj
  change g.perm (g.perm j) = j ∧ Bool.xor (g.flip j) (g.flip (g.perm j)) = false
  cases hf : g.flip j <;> simp [e, hf, Bool.xor]

/-- The precise input needed from the paper, stated in a local form.
Here 't' is the number of blocks, 'b' their size, '2*N' the field degree.
The last condition is obtained from the lifts of inverse three-cycles in
the alternating factors. No support bound on general relations is assumed. -/
structure BlockData (a : Fin d → M) (N b t : ℕ) : Prop where
  positive : 0 < d
  large : 3 ≤ b
  partition : d = b * t
  groupOrder : (Nat.factorial b / 2) ^ t ≤ 2 * N
  triples : IndependentTriples a
  lifts : ∀ i : Fin d, ∃ B : Finset (Fin d), b ≤ B.card ∧
    ∀ j ∈ B, i ≠ j →
      ∃ (g : SignedAction a) (S : Finset (Fin d)), S.card ≤ 3 ∧
        (∀ x, x ∉ S → g.perm x = x) ∧ g.perm (g.perm i) = j

/-- If a relation is nonzero, it is nonzero on at least b indices.
Every entry on the exhibited set has the same absolute value. -/
theorem wholeBlock {N b t : ℕ} (D : BlockData a N b t)
    {z : Fin d → ℤ} (hz : Relation a z) (i : Fin d) (hi : z i ≠ 0) :
    ∃ B : Finset (Fin d), b ≤ B.card ∧
      ∀ j ∈ B, z j ≠ 0 ∧ (z j = z i ∨ z j = -z i) := by
  obtain ⟨B, hB, moves⟩ := D.lifts i
  refine ⟨B, hB, ?_⟩
  intro j hj
  by_cases hij : i = j
  · subst j
    exact ⟨hi, Or.inl rfl⟩
  obtain ⟨g, S, hs, hp, hmap⟩ := moves j hj hij
  have hm : LocalMove a i j := by
    rw [← hmap]
    exact squareMove g S hs hp i
  have hsign := coefficient_sign D.triples hz hm
  exact ⟨by omega, hsign⟩

/-! ## 3. Multisets, products and exact cardinalities -/

/-- The multiset s contains exactly k labels. Writing its product in terms
of multiplicities handles repetitions, including k = 0. -/
def wordValue (a : Fin d → M) {k : ℕ} (s : Sym (Fin d) k) : M :=
  ∏ i, a i ^ (Multiset.count i (s : Multiset (Fin d)) : ℤ)

def IsBk (a : Fin d → M) (k : ℕ) : Prop :=
  Function.Injective (wordValue a (k := k))

def productSet (a : Fin d → M) (k : ℕ) : Finset M := by
  classical
  exact Finset.univ.image (wordValue a (k := k))

def diff {k : ℕ} (s u : Sym (Fin d) k) (i : Fin d) : ℤ :=
  (Multiset.count i (s : Multiset (Fin d)) : ℤ) - (Multiset.count i (u : Multiset (Fin d)) : ℤ)

theorem collision_relation {k : ℕ} {s u : Sym (Fin d) k}
    (h : wordValue a s = wordValue a u) : Relation a (diff s u) := by
  unfold Relation diff
  simp only [zpow_sub, ← div_eq_mul_inv, Finset.prod_div_distrib]
  change wordValue a s / wordValue a u = 1
  rw [h, div_self']

theorem diff_support {k : ℕ} (s u : Sym (Fin d) k) (B : Finset (Fin d))
    (hs : ∀ j ∈ B, diff s u j ≠ 0) : B.card ≤ 2 * k := by
  have hsub : B ⊆ ((s : Multiset (Fin d)) + (u : Multiset (Fin d))).toFinset := by
    intro j hj
    rw [Multiset.mem_toFinset, Multiset.mem_add]
    by_contra hmem
    have h₁ : j ∉ (s : Multiset (Fin d)) := fun hj' => hmem (Or.inl hj')
    have h₂ : j ∉ (u : Multiset (Fin d)) := fun hj' => hmem (Or.inr hj')
    apply hs j hj
    simp only [diff, Multiset.count_eq_zero.mpr h₁, Multiset.count_eq_zero.mpr h₂, sub_self]
  have hcard := (Finset.card_le_card hsub).trans
    (Multiset.toFinset_card_le ((s : Multiset (Fin d)) + (u : Multiset (Fin d))))
  have cs : (s : Multiset (Fin d)).card = k := Sym.card_coe
  have cu : (u : Multiset (Fin d)).card = k := Sym.card_coe
  rw [Multiset.card_add, cs, cu] at hcard
  omega

theorem blockSidon {N b t k : ℕ} (D : BlockData a N b t)
    (hk : 2 * k < b) : IsBk a k := by
  intro s u heq
  have hr := collision_relation heq
  apply Sym.ext
  apply Multiset.ext.mpr
  intro i
  change Multiset.count i (s : Multiset (Fin d)) = Multiset.count i (u : Multiset (Fin d))
  by_contra hne
  have hdiff : diff s u i ≠ 0 := by
    unfold diff
    omega
  obtain ⟨B, hB, h⟩ := wholeBlock D hr i hdiff
  have hsize := diff_support s u B (fun j hj => (h j hj).1)
  omega

theorem countProducts {k : ℕ} (h : IsBk a k) :
    (productSet a k).card = Nat.choose (d + k - 1) k := by
  classical
  unfold IsBk at h
  unfold productSet
  rw [Finset.card_image_of_injective _ h, Finset.card_univ,
      Sym.card_sym_eq_choose, Fintype.card_fin]

/-- The principal finite result. The assumptions are recorded in BlockData,
not in a new global logical declaration. -/
theorem finiteConclusion {N b t : ℕ} (D : BlockData a N b t) :
    Nat.factorial d ≤ (4 * t) ^ d * N ∧
    ∀ k : ℕ, 2 * k < b → IsBk a k ∧
      (productSet a k).card = Nat.choose (d + k - 1) k := by
  have hb : 2 ≤ b := le_trans (by decide : 2 ≤ 3) D.large
  refine ⟨degreeBound hb D.positive D.partition D.groupOrder, ?_⟩
  intro k hk
  have h := blockSidon D hk
  exact ⟨h, countProducts h⟩

/-! ## 3a. From actual alternating permutations to the finite certificate

An enumeration of 2N signed actions may repeat. We do not assume that the
choice of a lift is a homomorphism. The action on the PAIRS must realize
each independent tuple of alternating permutations on the given blocks.
-/

structure AlternatingAction (a : Fin d → M) (N b t : ℕ) where
  large : 3 ≤ b
  triples : IndependentTriples a
  lab : Fin d ≃ (Fin t × Fin b)
  actor : Fin (2 * N) → SignedAction a
  covers : ∀ p : Fin t → alternatingGroup (Fin b), ∃ h : Fin (2 * N),
    ∀ (c : Fin t) (i : Fin b), (actor h).perm (lab.symm (c, i)) =
      lab.symm (c, (p c).val i)

variable {N b t : ℕ}

/-- The cover itself supplies the order bound, by an injective choice of lifts. -/
theorem AlternatingAction.order_bound (R : AlternatingAction a N b t) :
    (Nat.factorial b / 2) ^ t ≤ 2 * N := by
  classical
  have hb := R.large
  letI : Nontrivial (Fin b) :=
    ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by
      intro he
      have bad : (0 : ℕ) = 1 := congrArg Fin.val he
      omega⟩⟩
  choose actorIndex hlift using R.covers
  have hinj : Function.Injective actorIndex := by
    intro p q he
    funext c
    apply Subtype.ext
    apply Equiv.ext
    intro i
    have h := hlift p c i
    rw [he, hlift q c i] at h
    exact congrArg Prod.snd (R.lab.symm.injective h.symm)
  have hcard := Fintype.card_le_of_injective actorIndex hinj
  simpa only [Fintype.card_fun, card_alternatingGroup, Fintype.card_fin] using hcard

private theorem thirdLetter (hb : 3 ≤ b) (u v : Fin b) :
    ∃ w : Fin b, w ≠ u ∧ w ≠ v := by
  by_contra h
  have sub : (Finset.univ : Finset (Fin b)) ⊆ ({u, v} : Finset (Fin b)) := by
    intro w _
    by_contra hw
    exact h ⟨w, by intro hw'; apply hw; simp [hw'],
                by intro hw'; apply hw; simp [hw']⟩
  have hcard := (Finset.card_le_card sub).trans (Finset.card_insert_le u {v})
  rw [Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at hcard
  omega

/-- Realize the inverse of the desired cycle by two transpositions in one
coordinate. Squaring the lift is dealt with separately by 'squareMove'. -/
theorem AlternatingAction.local_lift (R : AlternatingAction a N b t)
    (c : Fin t) (u v : Fin b) (huv : u ≠ v) :
    ∃ (g : SignedAction a) (S : Finset (Fin d)), S.card ≤ 3 ∧
      (∀ x, x ∉ S → g.perm x = x) ∧
      g.perm (g.perm (R.lab.symm (c, u))) = R.lab.symm (c, v) := by
  obtain ⟨w, hwu, hwv⟩ := thirdLetter R.large u v
  let τ : alternatingGroup (Fin b) :=
    ⟨Equiv.swap u v * Equiv.swap u w,
     (Equiv.Perm.isThreeCycle_swap_mul_swap_same huv hwu.symm hwv.symm).mem_alternatingGroup⟩
  let p : Fin t → alternatingGroup (Fin b) := fun c' => if c' = c then τ else 1
  have pc : p c = τ := if_pos rfl
  have h₁ : (p c).val u = w := by
    rw [pc]
    change Equiv.swap u v (Equiv.swap u w u) = w
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hwu hwv]
  have h₂ : (p c).val w = v := by
    rw [pc]
    change Equiv.swap u v (Equiv.swap u w w) = v
    rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
  obtain ⟨h, hh⟩ := R.covers p
  let f : Fin b → Fin d := fun x => R.lab.symm (c, x)
  let S : Finset (Fin d) := {f u, f v, f w}
  refine ⟨R.actor h, S, ?_, ?_, ?_⟩
  · have h₃ : S.card ≤ ({f v, f w} : Finset (Fin d)).card + 1 :=
      Finset.card_insert_le _ _
    have h₄ := Finset.card_insert_le (f v) {f w}
    rw [Finset.card_singleton] at h₄
    omega
  · intro x hx
    obtain ⟨⟨c', y⟩, rfl⟩ := R.lab.symm.surjective x
    rw [hh c' y]
    by_cases he : c' = c
    · subst c'
      have hyu : y ≠ u := by intro e; apply hx; simp [e, S, f]
      have hyv : y ≠ v := by intro e; apply hx; simp [e, S, f]
      have hyw : y ≠ w := by intro e; apply hx; simp [e, S, f]
      have hfix : (p c).val y = y := by
        rw [pc]
        change Equiv.swap u v (Equiv.swap u w y) = y
        rw [Equiv.swap_apply_of_ne_of_ne hyu hyw,
            Equiv.swap_apply_of_ne_of_ne hyu hyv]
      rw [hfix]
    · have hfix : (p c').val y = y := by
        have hp : p c' = 1 := if_neg he
        rw [hp] <;> rfl
      rw [hfix]
  · rw [hh c u, h₁, hh c w, h₂]

theorem AlternatingAction.toBlockData (R : AlternatingAction a N b t)
    (hd : 0 < d) : BlockData a N b t := by
  have hsize := Fintype.card_congr R.lab
  simp only [Fintype.card_prod, Fintype.card_fin] at hsize
  rw [Nat.mul_comm t b] at hsize
  refine ⟨hd, R.large, hsize, R.order_bound, R.triples, ?_⟩
  intro x
  obtain ⟨⟨c, u⟩, rfl⟩ := R.lab.symm.surjective x
  let f : Fin b → Fin d := fun y => R.lab.symm (c, y)
  have hinj : Function.Injective f := by
    intro i j hij
    exact congrArg Prod.snd (R.lab.symm.injective hij)
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] <;> exact le_rfl
  · intro y hy hxy
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
    have huv : u ≠ v := fun e => hxy (congrArg f e)
    exact R.local_lift c u v huv

end Relations


/-! ## 4. An explicit degree cutoff below the factorial threshold -/

/-- Pairing the factors in the factorial gives d^d ≤ (d!)^2. -/
theorem factorialLower (d : ℕ) : d ^ d ≤ (Nat.factorial d) ^ 2 := by
  have aux : ∀ k : ℕ, k ≤ d →
      d ^ k * Nat.factorial (d - k) ≤ Nat.factorial d * Nat.factorial k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have hs : d - k = (d - Nat.succ k) + 1 := by omega
      have he : Nat.factorial (d - k) =
          (d - k) * Nat.factorial (d - Nat.succ k) := by
        rw [hs, Nat.factorial_succ]
      have hh : d ≤ (d - k) * (k + 1) := by
        have ht : k ≤ (d - k) * k := by
          simpa using Nat.mul_le_mul_right k (show 1 ≤ d - k by omega)
        rw [Nat.mul_add, Nat.mul_one]
        omega
      calc
        d ^ Nat.succ k * Nat.factorial (d - Nat.succ k) =
            (d ^ k * Nat.factorial (d - Nat.succ k)) * d := by
              rw [pow_succ]; ring
        _ ≤ (d ^ k * Nat.factorial (d - Nat.succ k)) * ((d - k) * (k + 1)) :=
          Nat.mul_le_mul_left _ hh
        _ = (d ^ k * Nat.factorial (d - k)) * (k + 1) := by rw [he]; ring
        _ ≤ (Nat.factorial d * Nat.factorial k) * (k + 1) :=
          Nat.mul_le_mul_right _ (ih (by omega))
        _ = Nat.factorial d * Nat.factorial (Nat.succ k) := by
          rw [Nat.factorial_succ]; ring
  simpa [pow_two] using aux d le_rfl

/-- N ≤ (d!)^(q/(q+1)) is expressed without fractional powers. -/
theorem finiteCutoff {d N t q : ℕ} (hd : 0 < d)
    (hl : Nat.factorial d ≤ (4 * t) ^ d * N)
    (hu : N ^ (q + 1) ≤ (Nat.factorial d) ^ q) :
    d ≤ (4 * t) ^ (2 * (q + 1)) := by
  have hc : Nat.factorial d * (Nat.factorial d) ^ q ≤
      ((4 * t) ^ d) ^ (q + 1) * (Nat.factorial d) ^ q := by
    calc
      Nat.factorial d * (Nat.factorial d) ^ q = (Nat.factorial d) ^ (q + 1) := by
        rw [pow_succ, Nat.mul_comm]
      _ ≤ ((4 * t) ^ d * N) ^ (q + 1) := pow_le_pow_left₀ (Nat.zero_le _) hl _
      _ = ((4 * t) ^ d) ^ (q + 1) * N ^ (q + 1) := mul_pow _ _ _
      _ ≤ ((4 * t) ^ d) ^ (q + 1) * (Nat.factorial d) ^ q := Nat.mul_le_mul_left _ hu
  have hf : Nat.factorial d ≤ ((4 * t) ^ d) ^ (q + 1) := by
    by_contra h
    exact (not_lt_of_ge hc)
      (Nat.mul_lt_mul_of_pos_right (lt_of_not_ge h) (pow_pos (Nat.factorial_pos d) q))
  have hz : d ^ d ≤ ((4 * t) ^ (2 * (q + 1))) ^ d := by
    calc
      d ^ d ≤ (Nat.factorial d) ^ 2 := factorialLower d
      _ ≤ (((4 * t) ^ d) ^ (q + 1)) ^ 2 := pow_le_pow_left₀ (Nat.zero_le _) hf _
      _ = ((4 * t) ^ (2 * (q + 1))) ^ d := by
        simp only [← pow_mul]
        rw [show d * (q + 1) * 2 = 2 * (q + 1) * d by ring]
  exact (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) hd.ne').mp hz

/-- A completely explicit comparison with powers of a real logarithm. -/
theorem logPowerSmall {x : ℝ} {m : ℕ} (hm : 0 < m) (hx : 2 ≤ x)
    (hb : ((2 * m : ℕ) : ℝ) ^ (2 * m) < x) : (Real.log x) ^ m < x := by
  let k := 2 * m
  have hk : 0 < (k : ℝ) := by unfold k; positivity
  have hp : 0 < x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have he : (k : ℝ) * (Real.log x / (k : ℝ)) = Real.log x := by
    rw [mul_comm, div_mul_cancel₀ _ hk.ne']
  have hh : Real.log x ≤ (k : ℝ) * Real.exp (Real.log x / (k : ℝ)) := by
    calc
      Real.log x = (k : ℝ) * (Real.log x / (k : ℝ)) := he.symm
      _ ≤ (k : ℝ) * Real.exp (Real.log x / (k : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hk.le
        linarith [Real.add_one_le_exp (Real.log x / (k : ℝ))]
  have hlt : (Real.log x) ^ k < x ^ 2 := by
    calc
      (Real.log x) ^ k ≤ ((k : ℝ) * Real.exp (Real.log x / (k : ℝ))) ^ k :=
        pow_le_pow_left₀ hlog hh k
      _ = (k : ℝ) ^ k * x := by
        rw [mul_pow, ← Real.exp_nat_mul, he, Real.exp_log hp]
      _ < x ^ 2 := by rw [pow_two]; exact mul_lt_mul_of_pos_right hb hp
  by_contra h
  have hu : x ≤ (Real.log x) ^ m := le_of_not_gt h
  have hs : x ^ 2 ≤ ((Real.log x) ^ m) ^ 2 := pow_le_pow_left₀ hp.le hu 2
  rw [← pow_mul, Nat.mul_comm m 2] at hs
  exact (not_le_of_gt hlt) hs

/-- Convert a fixed real exponent to one fixed integer inequality, uniformly
in the two integer arguments. -/
theorem rationalExponent (ε : ℝ) (hε : 0 < ε) :
    ∃ q : ℕ, ∀ d N : ℕ,
      (N : ℝ) ≤ (Nat.factorial d : ℝ) ^ (1 - ε) →
      N ^ (q + 1) ≤ (Nat.factorial d) ^ q := by
  obtain ⟨q, hq⟩ := exists_nat_gt (1 / ε)
  have hmul : 1 < (q : ℝ) * ε := (div_lt_iff₀ hε).mp hq
  have he : (1 - ε) * ((q + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by
    push_cast
    nlinarith
  refine ⟨q, ?_⟩
  intro d N hu
  have hone : (1 : ℝ) ≤ (Nat.factorial d : ℝ) := by
    exact_mod_cast (show 1 ≤ Nat.factorial d from Nat.factorial_pos d)
  have hh : (N : ℝ) ^ (q + 1) ≤ (Nat.factorial d : ℝ) ^ q := by
    calc
      (N : ℝ) ^ (q + 1) ≤ ((Nat.factorial d : ℝ) ^ (1 - ε)) ^ (q + 1) :=
        pow_le_pow_left₀ (by positivity) hu _
      _ = (Nat.factorial d : ℝ) ^ ((1 - ε) * ((q + 1 : ℕ) : ℝ)) :=
        (Real.rpow_mul_natCast (by positivity) (1 - ε) (q + 1)).symm
      _ ≤ (Nat.factorial d : ℝ) ^ (q : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hone he
      _ = (Nat.factorial d : ℝ) ^ q := Real.rpow_natCast _ _
  exact_mod_cast hh

/-! ## 5. Polynomial data and the remaining mathematical input -/

/-- The standard Mahler measure of an integer polynomial, using Mathlib's
analytic definition after mapping coefficients to the complex numbers. -/
def measure (F : Polynomial ℤ) : ℝ :=
  (F.map (Int.castRingHom ℂ)).mahlerMeasure

/-- Field degree, computed over the rationals, rather than the order of the
permutation image on inverse pairs. -/
def splittingDegree (F : Polynomial ℤ) : ℕ :=
  Module.finrank ℚ (F.map (Int.castRingHom ℚ)).SplittingField

def rootAt {d : ℕ} (a : Fin d → ℂˣ) (x : Fin d × Bool) : ℂ :=
  if x.2 = true then (a x.1 : ℂ)⁻¹ else (a x.1 : ℂ)

/-- A polynomial with an arbitrary choice of one root from each pair.
The degree and the 2d distinct roots in inverse pairs encode reciprocity.
Separation says that no positive powers of different labels agree. -/
structure Family (d N : ℕ) where
  F : Polynomial ℤ
  a : Fin d → ℂˣ
  positive : 0 < d
  monic : F.Monic
  h_irred : Irreducible F
  degree : F.natDegree = 2 * d
  fieldDegree : splittingDegree F = 2 * N
  roots : ∀ x, rootAt a x ∈ F.aroots ℂ
  separated : ∀ x y, x ≠ y → ∀ m : ℕ, 0 < m → rootAt a x ^ m ≠ rootAt a y ^ m

/-- Kronecker's theorem in the direction needed here. -/
theorem one_lt_measure {d N : ℕ} (X : Family d N) : 1 < measure X.F := by
  have hlo : 1 ≤ measure X.F :=
    Polynomial.one_le_mahlerMeasure_of_ne_zero X.monic.ne_zero
  have hne : measure X.F ≠ 1 := by
    intro h
    let i : Fin d := ⟨0, X.positive⟩
    have hroot : (X.a i : ℂ) ∈ X.F.aroots ℂ := by
      simpa [rootAt] using X.roots (i, false)
    have hn : (X.a i : ℂ) ≠ 0 := (X.a i).ne_zero
    obtain ⟨m, hm, hp⟩ :=
      Polynomial.pow_eq_one_of_mahlerMeasure_eq_one (p := X.F) h hn hroot
    apply X.separated (i, false) (i, true) (by simp) m hm
    simp [rootAt, inv_pow, hp]
  exact lt_of_le_of_ne hlo (Ne.symm hne)

/-- UNPROVED INPUT. This is the only paper-specific premise of the final
conditional theorems. It includes the short independence and the alternating
block structure, together with the polylogarithmic bound on the block count.
C and d₀ are uniform in the polynomial and the choice of representatives. -/
def StructuralInput (C d₀ : ℕ) : Prop :=
  ∀ {d N : ℕ} (X : Family d N), d₀ ≤ d → 1 < measure X.F → measure X.F < 2 →
    ∃ b t : ℕ, Nonempty (AlternatingAction X.a N b t) ∧ (t : ℝ) ≤ (Real.log (d : ℝ)) ^ C

theorem absorbFour {t C : ℕ} {L : ℝ} (hL : 2 ≤ L) (ht : (t : ℝ) ≤ L ^ C) :
    ((4 * t : ℕ) : ℝ) ≤ L ^ (C + 2) := by
  push_cast
  calc
    (4 : ℝ) * t ≤ 4 * L ^ C := mul_le_mul_of_nonneg_left ht (by norm_num)
    _ = L ^ C * 4 := mul_comm _ _
    _ ≤ L ^ C * L ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (pow_nonneg (by linarith) _)
    _ = L ^ (C + 2) := (pow_add _ _ _).symm

/-- Theorem 1 with exact finite side conditions and an exponent C+2.
Both inequalities are written without division. -/
theorem paperTheoremOne {C d₀ d N : ℕ} (input : StructuralInput C d₀)
    (X : Family d N) (hd : d₀ ≤ d) (hL : 2 ≤ Real.log (d : ℝ))
    (hM : measure X.F < 2) :
    (Nat.factorial d : ℝ) ≤ (Real.log (d : ℝ)) ^ ((C + 2) * d) * N ∧
    ∀ k : ℕ, (k : ℝ) * (Real.log (d : ℝ)) ^ (C + 2) ≤ d →
      IsBk X.a k ∧ (productSet X.a k).card = Nat.choose (d + k - 1) k := by
  obtain ⟨b, t, ⟨R⟩, ht⟩ := input X hd (one_lt_measure X) hM
  have D := R.toBlockData X.positive
  obtain ⟨hdeg, hprod⟩ := finiteConclusion D
  have h4 := absorbFour hL ht
  constructor
  · calc
      (Nat.factorial d : ℝ) ≤ ((4 * t : ℕ) : ℝ) ^ d * (N : ℝ) := by
        exact_mod_cast hdeg
      _ ≤ ((Real.log (d : ℝ)) ^ (C + 2)) ^ d * (N : ℝ) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h4 d) (by positivity)
      _ = _ := by rw [pow_mul]
  · intro k hk
    apply hprod k
    by_contra h
    have hb : b ≤ 2 * k := le_of_not_gt h
    have hsmall : d ≤ 2 * k * t := D.partition.le.trans (Nat.mul_le_mul_right t hb)
    have hreal : (d : ℝ) ≤ 2 * (k : ℝ) * (t : ℝ) := by exact_mod_cast hsmall
    have hlarge := (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg k)).trans hk
    push_cast at hlarge
    have hpos : (0 : ℝ) < d := by exact_mod_cast X.positive
    nlinarith only [hreal, hlarge, hpos]


/-! ## 6. The uniform gap, Corollary 2 -/

/-- Northcott's finiteness theorem for bounded-degree integer polynomials
is already in Mathlib. The extra value 2 avoids taking the minimum of
an empty set. -/
theorem boundedDegreeGap (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ F : Polynomial ℤ, F.natDegree ≤ n → 1 < measure F → 1 + c ≤ measure F := by
  classical
  have hfin : {p : Polynomial ℤ | p.natDegree ≤ n ∧ measure p ≤ 2}.Finite := by
    simpa [measure] using (Polynomial.finite_mahlerMeasure_le n 2)
  let S : Finset ℝ := insert 2 ((hfin.toFinset.image measure).filter (fun y => 1 < y))
  have htwo : (2 : ℝ) ∈ S := Finset.mem_insert_self _ _
  have hne : S.Nonempty := ⟨2, htwo⟩
  let m : ℝ := S.min' hne
  have hmem : m ∈ S := Finset.min'_mem S hne
  have hm : 1 < m := by
    rcases Finset.mem_insert.mp hmem with h | h
    · rw [h]; norm_num
    · exact (Finset.mem_filter.mp h).2
  have hmax : m ≤ 2 := Finset.min'_le S 2 htwo
  refine ⟨m - 1, by linarith, by linarith, ?_⟩
  intro F hdeg hpos
  by_cases hsmall : measure F ≤ 2
  · have hset : F ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hdeg, hsmall⟩
    have hval : measure F ∈ S := by
      apply Finset.mem_insert_of_mem
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem measure hset, hpos⟩
    have hmin : m ≤ measure F := Finset.min'_le S _ hval
    linarith
  · linarith

/-- A natural-number threshold uniform in F. -/
def degreeLimit (d₀ C q E : ℕ) : ℕ :=
  let m := (C + 2) * (2 * (q + 1))
  max (max d₀ E) (max 2 ((2 * m) ^ (2 * m)))

theorem cutoffUnderInput {C d₀ d N q E : ℕ} (input : StructuralInput C d₀)
    (X : Family d N) (hE : Real.exp 2 < (E : ℝ)) (hM : measure X.F < 2)
    (hN : N ^ (q + 1) ≤ (Nat.factorial d) ^ q) :
    d ≤ degreeLimit d₀ C q E := by
  let m := (C + 2) * (2 * (q + 1))
  have hm : 0 < m := by unfold m; positivity
  by_contra h
  have hbig : max (max d₀ E) (max 2 ((2 * m) ^ (2 * m))) < d := lt_of_not_ge h
  have hd : d₀ ≤ d := le_trans (le_max_left _ E)
    (le_trans (le_max_left _ _) hbig.le)
  have hed : E ≤ d := le_trans (le_max_right d₀ _)
    (le_trans (le_max_left _ _) hbig.le)
  have hlim : max 2 ((2 * m) ^ (2 * m)) < d :=
    lt_of_le_of_lt (le_max_right _ _) hbig
  have hd2 : 2 ≤ d := le_trans (le_max_left _ _) hlim.le
  have hmLt : (2 * m) ^ (2 * m) < d := lt_of_le_of_lt (le_max_right _ _) hlim
  have hreal : (2 : ℝ) ≤ d := by exact_mod_cast hd2
  have hL : 2 ≤ Real.log (d : ℝ) := by
    apply (Real.le_log_iff_exp_le (by linarith : (0 : ℝ) < d)).mpr
    exact hE.le.trans (by exact_mod_cast hed)
  obtain ⟨b, t, ⟨R⟩, ht⟩ := input X hd (one_lt_measure X) hM
  have D := R.toBlockData X.positive
  have hu := finiteCutoff X.positive (finiteConclusion D).1 hN
  have hpoly : (d : ℝ) ≤ (Real.log (d : ℝ)) ^ m := by
    calc
      (d : ℝ) ≤ ((4 * t : ℕ) : ℝ) ^ (2 * (q + 1)) := by exact_mod_cast hu
      _ ≤ ((Real.log (d : ℝ)) ^ (C + 2)) ^ (2 * (q + 1)) :=
        pow_le_pow_left₀ (by positivity) (absorbFour hL ht) _
      _ = (Real.log (d : ℝ)) ^ m := (pow_mul _ _ _).symm
  exact (not_lt_of_ge hpoly) (logPowerSmall hm hreal (by exact_mod_cast hmLt))

/-- Conditional form of Corollary 2 for arbitrary positive real ε.
The only paper-specific premise is 'input'. No endpoint claim is made. -/
theorem subfactorialGap {C d₀ : ℕ} (input : StructuralInput C d₀)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ {d N : ℕ} (X : Family d N),
      (N : ℝ) ≤ (Nat.factorial d : ℝ) ^ (1 - ε) → 1 + c ≤ measure X.F := by
  obtain ⟨q, hq⟩ := rationalExponent ε hε
  obtain ⟨E, hE⟩ := exists_nat_gt (Real.exp 2)
  obtain ⟨c, hc, hc1, hgap⟩ := boundedDegreeGap (2 * degreeLimit d₀ C q E)
  refine ⟨c, hc, ?_⟩
  intro d N X hN
  by_cases hM : measure X.F < 2
  · have hbound := cutoffUnderInput input X hE hM (hq d N hN)
    refine hgap X.F ?_ (one_lt_measure X)
    rw [X.degree]
    exact Nat.mul_le_mul_left 2 hbound
  · linarith

/-! ## 7. Instantiation checks

These small examples use the same lemmas as the main argument. They do
not instantiate the unresolved structural theorem for a particular F.
-/

example : Nat.factorial 12 ≤ (2 * 3) ^ 12 * (Nat.factorial 4 / 2) ^ 3 := by
  exact factorialDefect 4 3 (by decide)

example {M : Type*} [CommGroup M] (a : Fin 14 → M) (N : ℕ)
    (D : BlockData a N 7 2) : (productSet a 3).card = 560 := by
  have h := ((finiteConclusion D).2 3 (by decide)).2
  exact h.trans (by decide)

-- Inspect both the types (including their premises) and the kernel dependencies.
#check AlternatingAction
#check BlockData
#check StructuralInput
#check finiteConclusion
#check paperTheoremOne
#check subfactorialGap
#print axioms factorialDefect
#print axioms wholeBlock
#print axioms countProducts
#print axioms AlternatingAction.toBlockData
#print axioms finiteConclusion
#print axioms fullIndependence
#print axioms paperTheoremOne
#print axioms boundedDegreeGap
#print axioms subfactorialGap

end
end MahlerBlocks

