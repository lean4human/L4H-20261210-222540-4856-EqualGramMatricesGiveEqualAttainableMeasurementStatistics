import Target

open Matrix
open scoped ComplexOrder

/-- Extend the compression to a POVM by giving the complement to outcome zero. -/
theorem transferPOVM_of_compression
    {m r : ℕ} {d₁ d₂ : Type}
    [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (φ : Fin m → d₁ → ℂ) (ψ : Fin m → d₂ → ℂ)
    (T : Matrix d₁ d₂ ℂ) (hT : ∀ i, T *ᵥ ψ i = φ i)
    (hfix : ∀ i, (Tᴴ * T) *ᵥ ψ i = ψ i)
    (hcomp : (1 - Tᴴ * T).PosSemidef)
    (hr : 0 < r) (M : Fin r → Matrix d₁ d₁ ℂ) (hM : IsPOVM M) :
    ∃ N : Fin r → Matrix d₂ d₂ ℂ, IsPOVM N ∧
      ∀ i o, expect (ψ i) (N o) = expect (φ i) (M o) := by
  classical
  let first : Fin r := ⟨0, hr⟩
  let D : Matrix d₂ d₂ ℂ := 1 - Tᴴ * T
  let remainder (o : Fin r) := if o = first then D else 0
  let N (o : Fin r) := Tᴴ * M o * T + remainder o
  have hsum : (∑ o, remainder o) = D := by simp [remainder]
  have hzero (i) : D *ᵥ ψ i = 0 := by
    simp [D, Matrix.sub_mulVec, hfix]
  have happ (i o) : remainder o *ᵥ ψ i = 0 := by
    by_cases ho : o = first <;> simp [remainder, ho, hzero]
  use N
  constructor
  · constructor
    · intro o
      have compressed := (hM.1 o).conjTranspose_mul_mul_same T
      have remPos : (remainder o).PosSemidef := by
        by_cases ho : o = first
        · simpa [remainder, ho, D] using hcomp
        · simp [remainder, ho, Matrix.PosSemidef.zero]
      exact compressed.add remPos
    · simp only [N, Finset.sum_add_distrib, hsum, ← Matrix.sum_mul, ← Matrix.mul_sum, hM.2]
      simp [D]
  · intro i o
    unfold expect
    simp only [N, Matrix.add_mulVec, happ, add_zero, ← Matrix.mulVec_mulVec, hT]
    rw [Matrix.dotProduct_mulVec]
    congr 1
    rw [← Matrix.star_mulVec]
    simp [hT]

/-- Equal achievable expectations in both directions give equal optimal success. -/
theorem equal_optSucc_of_transfers
    {m : ℕ} {d₁ d₂ : Type}
    [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (φ : Fin m → d₁ → ℂ) (ψ : Fin m → d₂ → ℂ)
    (forward : ∀ M : Fin m → Matrix d₁ d₁ ℂ, IsPOVM M →
      ∃ N : Fin m → Matrix d₂ d₂ ℂ, IsPOVM N ∧
        ∀ i o, expect (ψ i) (N o) = expect (φ i) (M o))
    (reverse : ∀ N : Fin m → Matrix d₂ d₂ ℂ, IsPOVM N →
      ∃ M : Fin m → Matrix d₁ d₁ ℂ, IsPOVM M ∧
        ∀ i o, expect (ψ i) (N o) = expect (φ i) (M o))
    (η : Fin m → ℝ) : optSucc η φ = optSucc η ψ := by
  have equalOn (M : Fin m → Matrix d₁ d₁ ℂ) (N : Fin m → Matrix d₂ d₂ ℂ)
      (agree : ∀ i o, expect (ψ i) (N o) = expect (φ i) (M o)) :
      succProb η φ M = succProb η ψ N := by
    simp only [succProb, agree]
  unfold optSucc
  congr 1
  ext x
  constructor
  · rintro ⟨M, hm, hx⟩
    obtain ⟨N, hn, same⟩ := forward M hm
    exact ⟨N, hn, hx.trans (equalOn M N same)⟩
  · rintro ⟨N, hn, hx⟩
    obtain ⟨M, hm, same⟩ := reverse N hn
    exact ⟨M, hm, hx.trans (equalOn M N same).symm⟩

/-- Equal column Gram matrices give equal pairings of all linear combinations. -/
theorem equal_pairings_of_equal_gram
    {k d₁ d₂ : Type} [Fintype k] [DecidableEq k]
    [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (A : Matrix d₁ k ℂ) (B : Matrix d₂ k ℂ)
    (gram : Aᴴ * A = Bᴴ * B) :
    ∀ x y, inner ℂ (A.toEuclideanLin x) (A.toEuclideanLin y) =
      inner ℂ (B.toEuclideanLin x) (B.toEuclideanLin y) := by
  intro x y
  have move {d : Type} [Fintype d] [DecidableEq d] (C : Matrix d k ℂ) :
      inner ℂ (C.toEuclideanLin x) (C.toEuclideanLin y) =
        inner ℂ x ((Cᴴ * C).toEuclideanLin y) := by
    rw [Matrix.toLpLin_mul_same, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.comp_apply, LinearMap.adjoint_inner_right]
  rw [move A, move B, gram]

/-- The first matrix descends to the range of the second through their common kernel. -/
theorem exists_range_transfer_of_equal_gram
    {k d₁ d₂ : Type} [Fintype k] [DecidableEq k]
    [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (A : Matrix d₁ k ℂ) (B : Matrix d₂ k ℂ)
    (gram : Aᴴ * A = Bᴴ * B) :
    ∃ F : LinearMap.range B.toEuclideanLin →ₗ[ℂ] EuclideanSpace ℂ d₁,
      (∀ x, F ⟨B.toEuclideanLin x, ⟨x, rfl⟩⟩ = A.toEuclideanLin x) ∧
      ∀ x y, inner ℂ (F x) (F y) = inner ℂ x y := by
  let a := A.toEuclideanLin
  let b := B.toEuclideanLin
  have agree := equal_pairings_of_equal_gram A B gram
  have ker : LinearMap.ker b ≤ LinearMap.ker a := by
    intro x hx
    change b x = 0 at hx
    change a x = 0
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    change inner ℂ (a x) (a x) = 0
    rw [agree x x]
    change inner ℂ (b x) (b x) = 0
    simp [hx]
  let lift := (LinearMap.ker b).liftQ a ker
  let F := lift.comp b.quotKerEquivRange.symm.toLinearMap
  have F_apply (x) : F ⟨b x, ⟨x, rfl⟩⟩ = a x := by
    change lift (b.quotKerEquivRange.symm ⟨b x, ⟨x, rfl⟩⟩) = a x
    calc
      _ = lift ((LinearMap.ker b).mkQ x) :=
        congrArg lift (b.quotKerEquivRange_symm_apply_image x (LinearMap.mem_range_self b x))
      _ = a x := Submodule.liftQ_apply _ _ _
  refine ⟨F, F_apply, ?_⟩
  intro ⟨u, hu⟩ ⟨v, hv⟩
  obtain ⟨x, hx⟩ := hu
  obtain ⟨y, hy⟩ := hv
  subst u
  subst v
  rw [F_apply, F_apply]
  exact agree x y

theorem exists_compression_of_equal_gram
    {m : ℕ} {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (φ : Fin m → d₁ → ℂ) (ψ : Fin m → d₂ → ℂ)
    (gram : ∀ i j, star (φ i) ⬝ᵥ φ j = star (ψ i) ⬝ᵥ ψ j) :
    ∃ T : Matrix d₁ d₂ ℂ,
      (∀ i, T *ᵥ ψ i = φ i) ∧ (∀ i, (Tᴴ * T) *ᵥ ψ i = ψ i) ∧
        (1 - Tᴴ * T).PosSemidef := by
  let A : Matrix d₁ (Fin m) ℂ := Matrix.of fun x i => φ i x
  let B : Matrix d₂ (Fin m) ℂ := Matrix.of fun x i => ψ i x
  have same : Aᴴ * A = Bᴴ * B := by
    ext i j
    exact gram i j
  obtain ⟨F, hF, isom⟩ := exists_range_transfer_of_equal_gram A B same
  let S := LinearMap.range B.toEuclideanLin
  let P := S.orthogonalProjectionOnto
  let L := F.comp P.toLinearMap
  let T := Matrix.toEuclideanLin.symm L
  have eT : T.toEuclideanLin = L := LinearEquiv.apply_symm_apply _ _
  have proj : (Tᴴ * T).toEuclideanLin = S.starProjection.toLinearMap := by
    rw [Matrix.toLpLin_mul_same, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, eT]
    apply LinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    change inner ℂ (L.adjoint (L x)) y = inner ℂ ((P x : S) : EuclideanSpace ℂ d₂) y
    rw [LinearMap.adjoint_inner_left]
    change inner ℂ (F (P x)) (F (P y)) = _
    rw [isom]
    change inner ℂ ((P x : S) : EuclideanSpace ℂ d₂) ((P y : S) : EuclideanSpace ℂ d₂) = _
    have orth := S.starProjection_inner_eq_zero y (S.starProjection x) (S.starProjection_apply_mem x)
    have equal : inner ℂ y (S.starProjection x) =
        inner ℂ (S.starProjection y) (S.starProjection x) := by
      rw [inner_sub_left, sub_eq_zero] at orth
      exact orth
    change inner ℂ (S.starProjection x) (S.starProjection y) = inner ℂ (S.starProjection x) y
    calc
      _ = star (inner ℂ (S.starProjection y) (S.starProjection x)) :=
        (inner_conj_symm _ _).symm
      _ = star (inner ℂ y (S.starProjection x)) := congrArg star equal.symm
      _ = _ := inner_conj_symm _ _
  have columnA (i : Fin m) :
      A.toEuclideanLin (WithLp.toLp 2 (Pi.single i 1)) = WithLp.toLp 2 (φ i) := by
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_single_one]
    rfl
  have columnB (i : Fin m) :
      B.toEuclideanLin (WithLp.toLp 2 (Pi.single i 1)) = WithLp.toLp 2 (ψ i) := by
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_single_one]
    rfl
  have memS (i : Fin m) : (WithLp.toLp 2 (ψ i) : EuclideanSpace ℂ d₂) ∈ S :=
    ⟨WithLp.toLp 2 (Pi.single i 1), columnB i⟩
  refine ⟨T, ?_, ?_, ?_⟩
  · intro i
    let x : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 (Pi.single i 1)
    have pEq : P (B.toEuclideanLin x) = ⟨B.toEuclideanLin x, LinearMap.mem_range_self _ x⟩ :=
      S.orthogonalProjectionOnto_mem_subspace_eq_self
        (⟨B.toEuclideanLin x, LinearMap.mem_range_self _ x⟩ : S)
    have mapped : T.toEuclideanLin (WithLp.toLp 2 (ψ i)) = WithLp.toLp 2 (φ i) := by
      rw [← columnB i, ← columnA i, eT]
      change F (P (B.toEuclideanLin x)) = A.toEuclideanLin x
      rw [pEq]
      exact hF x
    exact congrArg WithLp.ofLp mapped
  · intro i
    have fixed : (Tᴴ * T).toEuclideanLin (WithLp.toLp 2 (ψ i)) = WithLp.toLp 2 (ψ i) := by
      rw [proj]
      exact S.starProjection_eq_self_iff.mpr (memS i)
    exact congrArg WithLp.ofLp fixed
  · rw [← Matrix.isPositive_toEuclideanLin_iff]
    rw [map_sub, Matrix.toLpLin_one, proj]
    have eq : Sᗮ.starProjection.toLinearMap = LinearMap.id - S.starProjection.toLinearMap := by
      apply LinearMap.ext
      intro x
      exact S.starProjection_orthogonal_val x
    rw [← eq]
    exact Sᗮ.isSymmetricProjection_starProjection.isPositive

theorem wishpool_solution : wishpool_target_prop := by
  intro m d₁ d₂ _ _ _ _ φ ψ _ gram
  obtain ⟨T, act, fix, positive⟩ := exists_compression_of_equal_gram φ ψ gram
  have forward (r : ℕ) (hr : 0 < r) (M) (hM) :=
    transferPOVM_of_compression φ ψ T act fix positive hr M hM
  refine ⟨forward, ?_⟩
  intro η _ total
  have hm : 0 < m := by
    by_contra! h
    have he : m = 0 := Nat.le_zero.mp h
    subst m
    simp at total
  obtain ⟨U, actU, fixU, positiveU⟩ :=
    exists_compression_of_equal_gram ψ φ (fun i j => (gram i j).symm)
  apply equal_optSucc_of_transfers φ ψ (forward m hm) _ η
  intro N hN
  obtain ⟨M, hM, same⟩ := transferPOVM_of_compression ψ φ U actU fixU positiveU hm N hN
  exact ⟨M, hM, fun i o => (same i o).symm⟩
