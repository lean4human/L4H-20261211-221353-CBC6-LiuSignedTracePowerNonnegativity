import Target

def hammingWeight {α : Type*} [Fintype α] (x : α → Fin 2) : ℕ :=
  (Finset.univ.filter (fun i => x i = 1)).card

noncomputable def dicke62 (w : Fin 6 → Fin 2) : ℂ :=
  if hammingWeight w = 2 then ((1 / Real.sqrt 15 : ℝ) : ℂ) else 0

lemma card_hammingWeight {α : Type*} [Fintype α] [DecidableEq α] (m : ℕ) :
    (Finset.univ.filter (fun x : α → Fin 2 => hammingWeight x = m)).card =
      Nat.choose (Fintype.card α) m := by
  rw [← Finset.card_univ, ← Finset.card_powersetCard]
  refine Finset.card_bij
    (fun (x : α → Fin 2) _ => Finset.univ.filter (fun i => x i = 1)) ?_ ?_ ?_
  · intro x hx
    have hxm : (Finset.univ.filter (fun i => x i = 1)).card = m := (Finset.mem_filter.mp hx).2
    simp [Finset.mem_powersetCard, hxm]
  · intro x _ y _ hxy
    funext i
    have hi : (x i = 1) ↔ (y i = 1) := by
      have := Finset.ext_iff.mp hxy i
      simpa using this
    have hfin2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
    rcases hfin2 (x i) with hx | hx <;> rcases hfin2 (y i) with hy | hy <;> simp_all
  · intro s hs
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs
    refine ⟨fun i => if i ∈ s then 1 else 0, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      unfold hammingWeight
      have hfilt : Finset.univ.filter (fun i : α => (if i ∈ s then (1 : Fin 2) else 0) = 1) = s := by
        ext i; simp
      rw [hfilt]
      exact hs
    · ext i
      simp

lemma dicke62_norm :
    Finset.univ.sum (fun w : Fin 6 → Fin 2 => ‖dicke62 w‖ ^ 2) = 1 := by
  have hterm : ∀ w : Fin 6 → Fin 2,
      ‖dicke62 w‖ ^ 2 = if hammingWeight w = 2 then (1 / 15 : ℝ) else 0 := by
    intro w
    by_cases hw : hammingWeight w = 2
    · simp only [dicke62, hw, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    · simp [dicke62, hw]
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      card_hammingWeight]
  norm_num [Fintype.card_fin, Nat.choose]

lemma hammingWeight_combine (S : Finset (Fin 6))
    (x : ↥S → Fin 2) (y : {i : Fin 6 // i ∉ S} → Fin 2) :
    hammingWeight (fun i : Fin 6 => if h : i ∈ S then x ⟨i, h⟩ else y ⟨i, h⟩) =
      hammingWeight x + hammingWeight y := by
  unfold hammingWeight
  have hdisj : Disjoint
      ((Finset.univ.filter (fun i : Fin 6 => (if h : i ∈ S then x ⟨i, h⟩ else y ⟨i, h⟩) = 1)).filter (· ∈ S))
      ((Finset.univ.filter (fun i : Fin 6 => (if h : i ∈ S then x ⟨i, h⟩ else y ⟨i, h⟩) = 1)).filter (· ∉ S)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    exact (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2
  have hunion :
      Finset.univ.filter (fun i : Fin 6 => (if h : i ∈ S then x ⟨i, h⟩ else y ⟨i, h⟩) = 1) =
        ((Finset.univ.filter (fun i : Fin 6 => (if h : i ∈ S then x ⟨i, h⟩ else y ⟨i, h⟩) = 1)).filter (· ∈ S)) ∪
        ((Finset.univ.filter (fun i : Fin 6 => (if h : i ∈ S then x ⟨i, h⟩ else y ⟨i, h⟩) = 1)).filter (· ∉ S)) := by
    ext a
    by_cases ha : a ∈ S <;> simp [ha]
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  congr 1
  · refine Finset.card_bij (fun a ha => ⟨a, (Finset.mem_filter.mp ha).2⟩) ?_ ?_ ?_
    · intro a ha
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
      have h2 := (Finset.mem_filter.mp ha).2
      simp [h2] at h1 ⊢
      exact h1
    · intro a₁ _ a₂ _ h
      exact congr_arg Subtype.val h
    · intro b hb
      refine ⟨b.1, ?_, by simp⟩
      have hb1 := (Finset.mem_filter.mp hb).2
      simp [b.2, hb1]
  · refine Finset.card_bij (fun a ha => ⟨a, (Finset.mem_filter.mp ha).2⟩) ?_ ?_ ?_
    · intro a ha
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
      have h2 := (Finset.mem_filter.mp ha).2
      simp [h2] at h1 ⊢
      exact h1
    · intro a₁ _ a₂ _ h
      exact congr_arg Subtype.val h
    · intro b hb
      refine ⟨b.1, ?_, by simp⟩
      have hb1 := (Finset.mem_filter.mp hb).2
      simp [b.2, hb1]

lemma card_not_mem_fin6 (S : Finset (Fin 6)) :
    Fintype.card {i : Fin 6 // i ∉ S} = 6 - S.card := by
  have h1 : Fintype.card {i : Fin 6 // i ∉ S} = (Finset.univ.filter (fun i : Fin 6 => i ∉ S)).card :=
    Fintype.card_subtype _
  rw [h1]
  have h2 : Finset.univ.filter (fun i : Fin 6 => i ∉ S) = Finset.univ \ S := by
    ext i; simp
  rw [h2, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]

lemma blockConst_trace_cube {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℕ) (g : ℕ → ℂ) (N : ℕ) (hg : ∀ k, N ≤ k → g k = 0)
    (M : Matrix α α ℂ) (hM : ∀ r c, M r c = if f r = f c then g (f r) else 0) :
    Matrix.trace (M ^ 3) =
      Finset.sum (Finset.range N) (fun w =>
        (((Finset.univ.filter (fun x : α => f x = w)).card : ℂ) * g w) ^ 3) := by
  have hM2 : ∀ r c, (M * M) r c =
      if f r = f c then ((Finset.univ.filter (fun x : α => f x = f r)).card : ℂ) * g (f r) ^ 2
      else 0 := by
    intro r c
    rw [Matrix.mul_apply]
    by_cases hrc : f r = f c
    · simp only [hrc, ↓reduceIte]
      have hterm : ∀ k : α, M r k * M k c = if f k = f c then g (f c) ^ 2 else 0 := by
        intro k
        rw [hM r k, hM k c, hrc]
        by_cases hk : f k = f c
        · simp [hk, pow_two]
        · have hk' : f c ≠ f k := Ne.symm hk
          simp [hk, hk']
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    · simp only [hrc, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [hM r k, hM k c]
      by_cases hrk : f r = f k
      · have hkc : f k ≠ f c := by rw [← hrk]; exact hrc
        simp [hrk, hkc]
      · simp [hrk]
  have hM3_diag : ∀ r, (M ^ 3) r r =
      ((Finset.univ.filter (fun x : α => f x = f r)).card : ℂ) ^ 2 * g (f r) ^ 3 := by
    intro r
    have hpow : M ^ 3 = (M * M) * M := by rw [pow_succ, pow_two]
    rw [hpow, Matrix.mul_apply]
    have hterm : ∀ k : α, (M * M) r k * M k r =
        if f k = f r then ((Finset.univ.filter (fun x : α => f x = f r)).card : ℂ) * g (f r) ^ 3
        else 0 := by
      intro k
      rw [hM2 r k, hM k r]
      by_cases hkr : f k = f r
      · simp [hkr, pow_succ]
        ring
      · have hrk : f r ≠ f k := Ne.symm hkr
        simp [hkr, hrk]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, hM3_diag]
  have hsplit : ∀ r : α,
      ((Finset.univ.filter (fun x : α => f x = f r)).card : ℂ) ^ 2 * g (f r) ^ 3 =
        Finset.sum (Finset.range N) (fun w =>
          if f r = w then ((Finset.univ.filter (fun x : α => f x = w)).card : ℂ) ^ 2 * g w ^ 3
          else 0) := by
    intro r
    by_cases hr : f r < N
    · rw [Finset.sum_eq_single (f r)]
      · simp
      · intro w _ hwr; simp [Ne.symm hwr]
      · intro h; exact absurd (Finset.mem_range.mpr hr) h
    · have h0 : g (f r) = 0 := hg (f r) (not_lt.mp hr)
      rw [h0, zero_pow (by norm_num), mul_zero]
      symm
      refine Finset.sum_eq_zero fun w hw => ?_
      have hne : f r ≠ w := by
        have hwlt := Finset.mem_range.mp hw
        omega
      simp [hne]
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  ring

lemma dicke62_reduced_entry (S : Finset (Fin 6)) (row col : ↥S → Fin 2) :
    Finset.univ.sum (fun y : {i : Fin 6 // i ∉ S} → Fin 2 =>
      dicke62 (fun i : Fin 6 => if h : i ∈ S then row ⟨i, h⟩ else y ⟨i, h⟩) *
      star (dicke62 (fun i : Fin 6 => if h : i ∈ S then col ⟨i, h⟩ else y ⟨i, h⟩))) =
      if hammingWeight row = hammingWeight col then
        (if hammingWeight row ≤ 2 then
          (((Nat.choose (6 - S.card) (2 - hammingWeight row) : ℝ) / 15 : ℝ) : ℂ)
        else 0)
      else 0 := by
  have hterm : ∀ y : {i : Fin 6 // i ∉ S} → Fin 2,
      dicke62 (fun i : Fin 6 => if h : i ∈ S then row ⟨i, h⟩ else y ⟨i, h⟩) *
      star (dicke62 (fun i : Fin 6 => if h : i ∈ S then col ⟨i, h⟩ else y ⟨i, h⟩)) =
      if hammingWeight row + hammingWeight y = 2 ∧ hammingWeight col + hammingWeight y = 2 then
        (((1 / 15 : ℝ) : ℂ))
      else 0 := by
    intro y
    unfold dicke62
    rw [hammingWeight_combine, hammingWeight_combine]
    by_cases h1 : hammingWeight row + hammingWeight y = 2
    · by_cases h2 : hammingWeight col + hammingWeight y = 2
      · simp only [h1, h2, and_self, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
        rw [← Complex.ofReal_mul]
        congr 1
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
      · simp [h1, h2]
    · simp [h1]
  simp_rw [hterm]
  by_cases hrc : hammingWeight row = hammingWeight col
  · simp only [hrc, ↓reduceIte, and_self]
    by_cases hle : hammingWeight col ≤ 2
    · simp only [hle, ↓reduceIte]
      have hcond : ∀ y : {i : Fin 6 // i ∉ S} → Fin 2,
          (hammingWeight col + hammingWeight y = 2) ↔ (hammingWeight y = 2 - hammingWeight col) := by
        intro y; omega
      simp_rw [hcond]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          card_hammingWeight, card_not_mem_fin6]
      push_cast
      ring
    · simp only [hle, ↓reduceIte]
      refine Finset.sum_eq_zero fun y _ => ?_
      have hne : hammingWeight col + hammingWeight y ≠ 2 := by omega
      simp [hne]
  · simp only [hrc, ↓reduceIte]
    refine Finset.sum_eq_zero fun y _ => ?_
    have hne : ¬ (hammingWeight row + hammingWeight y = 2 ∧ hammingWeight col + hammingWeight y = 2) := by
      intro ⟨h1, h2⟩
      exact hrc (by omega)
    simp [hne]

lemma dicke62_trace_cube_re (S : Finset (Fin 6)) :
    (let combine (x : ↥S → Fin 2)
        (y : {i : Fin 6 // i ∉ S} → Fin 2) (i : Fin 6) : Fin 2 :=
      if h : i ∈ S then x ⟨i, h⟩ else y ⟨i, h⟩
     let reduced : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ :=
       fun row column =>
         Finset.univ.sum (fun y => dicke62 (combine row y) * star (dicke62 (combine column y)))
     (Matrix.trace (reduced ^ 3)).re) =
      Finset.sum (Finset.range 3) (fun w =>
        (((Nat.choose S.card w : ℝ) * ((Nat.choose (6 - S.card) (2 - w) : ℝ) / 15)) ^ 3)) := by
  dsimp only
  let g : ℕ → ℂ := fun w =>
    if w ≤ 2 then (((Nat.choose (6 - S.card) (2 - w) : ℝ) / 15 : ℝ) : ℂ) else 0
  have htr := blockConst_trace_cube
    (α := ↥S → Fin 2) hammingWeight g 3 (fun k hk => by simp [g, show ¬ k ≤ 2 by omega])
    (fun row column =>
      Finset.univ.sum (fun y : {i : Fin 6 // i ∉ S} → Fin 2 =>
        dicke62 (fun i => if h : i ∈ S then row ⟨i, h⟩ else y ⟨i, h⟩) *
        star (dicke62 (fun i => if h : i ∈ S then column ⟨i, h⟩ else y ⟨i, h⟩))))
    (fun r c => dicke62_reduced_entry S r c)
  rw [htr, Complex.re_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hwle : w ≤ 2 := by have := Finset.mem_range.mp hw; omega
  rw [card_hammingWeight, Fintype.card_coe]
  simp only [g, hwle, ↓reduceIte]
  norm_cast

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have h0 := h 6 3 (by norm_num) (by norm_num) dicke62 dicke62_norm (fun _ => 1)
  dsimp only at h0
  have hterm : ∀ S : Finset (Fin 6),
      (-1 : ℝ) ^ (S.sum (fun _ => (1 : Fin 2).val)) *
        (if S = ∅ then (1 : ℝ) else
          let combine (x : ↥S → Fin 2)
              (y : {i : Fin 6 // i ∉ S} → Fin 2) (i : Fin 6) : Fin 2 :=
            if h : i ∈ S then x ⟨i, h⟩ else y ⟨i, h⟩
          let reduced : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ :=
            fun row column =>
              Finset.univ.sum (fun y => dicke62 (combine row y) * star (dicke62 (combine column y)))
          (Matrix.trace (reduced ^ 3)).re) =
      (-1 : ℝ) ^ S.card *
        Finset.sum (Finset.range 3) (fun w =>
          (((Nat.choose S.card w : ℝ) * ((Nat.choose (6 - S.card) (2 - w) : ℝ) / 15)) ^ 3)) := by
    intro S
    have hsum1 : S.sum (fun _ => (1 : Fin 2).val) = S.card := by
      simp
    rw [hsum1]
    congr 1
    by_cases hS : S = ∅
    · subst hS
      norm_num [Finset.sum_range_succ, Nat.choose]
    · simp only [hS, ↓reduceIte]
      exact dicke62_trace_cube_re S
  have hpowset :
      Finset.sum (Finset.univ : Finset (Fin 6)).powerset
        (fun S => (-1 : ℝ) ^ S.card *
          Finset.sum (Finset.range 3) (fun w =>
            (((Nat.choose S.card w : ℝ) * ((Nat.choose (6 - S.card) (2 - w) : ℝ) / 15)) ^ 3))) =
      Finset.sum (Finset.range 7) (fun m =>
        (Nat.choose 6 m : ℝ) * ((-1 : ℝ) ^ m *
          Finset.sum (Finset.range 3) (fun w =>
            (((Nat.choose m w : ℝ) * ((Nat.choose (6 - m) (2 - w) : ℝ) / 15)) ^ 3)))) := by
    have hsplit : ∀ S ∈ (Finset.univ : Finset (Fin 6)).powerset,
        (-1 : ℝ) ^ S.card *
          Finset.sum (Finset.range 3) (fun w =>
            (((Nat.choose S.card w : ℝ) * ((Nat.choose (6 - S.card) (2 - w) : ℝ) / 15)) ^ 3)) =
        Finset.sum (Finset.range 7) (fun m =>
          if S.card = m then
            (-1 : ℝ) ^ m *
              Finset.sum (Finset.range 3) (fun w =>
                (((Nat.choose m w : ℝ) * ((Nat.choose (6 - m) (2 - w) : ℝ) / 15)) ^ 3))
          else 0) := by
      intro S _
      have hlt : S.card < 7 := by
        have := S.card_le_univ
        rw [Fintype.card_fin] at this
        omega
      symm
      rw [Finset.sum_eq_single S.card]
      · simp
      · intro m _ hm; simp [Ne.symm hm]
      · intro hm; exact absurd (Finset.mem_range.mpr hlt) hm
    rw [Finset.sum_congr rfl hsplit, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hfilt : (Finset.univ : Finset (Fin 6)).powerset.filter (fun S => S.card = m) =
        (Finset.univ : Finset (Fin 6)).powersetCard m := by
      ext S
      simp [Finset.mem_powersetCard]
    rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hsum_eq :
      Finset.sum (Finset.univ : Finset (Fin 6)).powerset
        (fun S => (-1 : ℝ) ^ (S.sum (fun _ => (1 : Fin 2).val)) *
          (if S = ∅ then (1 : ℝ) else
            let combine (x : ↥S → Fin 2)
                (y : {i : Fin 6 // i ∉ S} → Fin 2) (i : Fin 6) : Fin 2 :=
              if h : i ∈ S then x ⟨i, h⟩ else y ⟨i, h⟩
            let reduced : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ :=
              fun row column =>
                Finset.univ.sum (fun y => dicke62 (combine row y) * star (dicke62 (combine column y)))
            (Matrix.trace (reduced ^ 3)).re)) = (-4 / 25 : ℝ) := by
    rw [Finset.sum_congr rfl (fun S _ => hterm S), hpowset]
    norm_num [Finset.sum_range_succ, Nat.choose]
  rw [hsum_eq] at h0
  norm_num at h0
