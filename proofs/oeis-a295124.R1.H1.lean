import OMAReductions.R_oeis_a295124_R1

-- Credit: @AuroraDysis
namespace A295124Local

def Admissible (k : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ t : ℕ, ¬p ∣ t ∧
    ∀ d e : ℕ, k = d * e → ¬p ∣ 2*d + e*t ∧ ¬p ∣ 2*d*t + e

theorem admissible_iff (k : ℕ) : Admissible k ↔ Odd k ∧ Squarefree k := by
  constructor
  · intro h
    constructor
    · rcases Nat.even_or_odd k with ⟨v, hv⟩ | ho
      · obtain ⟨t, _, ht⟩ := h 2 Nat.prime_two
        exact False.elim ((ht 1 k (by simp)).1 ⟨1 + v*t, by rw [hv]; ring⟩)
      · exact ho
    · apply Nat.squarefree_iff_prime_squarefree.mpr
      intro p hp ⟨b, hb⟩
      obtain ⟨t, _, ht⟩ := h p hp
      exact (ht p (p*b) (by rw [hb]; ring)).1 ⟨2 + b*t, by ring⟩
  · rintro ⟨ho, hsf⟩ p hp
    by_cases htwo : p = 2
    · subst p
      refine ⟨1, by decide, ?_⟩
      intro d e hde
      have he : ¬2 ∣ e := by
        intro hd
        have h : 2 ∣ k := hde ▸ dvd_mul_of_dvd_right hd d
        obtain ⟨v, hv⟩ := ho
        omega
      simp only [Nat.mul_one]
      constructor <;> omega
    let _ : Fact p.Prime := ⟨hp⟩
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h
      have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
      have := Nat.le_of_dvd (by decide : 0 < 2) hd
      have := hp.two_le
      omega
    by_cases hpk : p ∣ k
    · refine ⟨1, hp.not_dvd_one, ?_⟩
      intro d e hde
      have hnd : ¬(p ∣ d ∧ p ∣ e) := by
        rintro ⟨hd, he⟩
        exact Nat.squarefree_iff_prime_squarefree.mp hsf p hp (hde ▸ mul_dvd_mul hd he)
      have hn : (2 : ZMod p)*d + e ≠ 0 := by
        rcases hp.dvd_mul.mp (hde ▸ hpk) with hd | he
        · have hd0 := (ZMod.natCast_eq_zero_iff d p).mpr hd
          simpa [hd0] using mt (ZMod.natCast_eq_zero_iff e p).mp (fun he => hnd ⟨hd, he⟩)
        · have he0 := (ZMod.natCast_eq_zero_iff e p).mpr he
          have hd0 := mt (ZMod.natCast_eq_zero_iff d p).mp (fun hd => hnd ⟨hd, he⟩)
          simpa [he0] using mul_ne_zero h2 hd0
      have hn' : ¬p ∣ 2*d + e := by
        intro h
        exact hn (by simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
          (ZMod.natCast_eq_zero_iff _ p).mpr h)
      simpa using And.intro hn' hn'
    -- If either form vanishes, -2*k*u equals (2*d)^2 or e^2, respectively.
    · obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod p)
        (by rwa [ZMod.ringChar_zmod_n])
      have ha0 : a ≠ 0 := by
        rintro rfl
        exact ha ⟨0, by simp⟩
      have hc : -(2 * (k : ZMod p)) ≠ 0 :=
        neg_ne_zero.mpr (mul_ne_zero h2 (mt (ZMod.natCast_eq_zero_iff k p).mp hpk))
      let u := a / -(2 * (k : ZMod p))
      have hu : -(2 * (k : ZMod p)) * u = a := by
        rw [mul_comm]
        exact div_mul_cancel₀ a hc
      refine ⟨u.val, ?_, ?_⟩
      · intro h
        exact div_ne_zero ha0 hc (by simpa only [ZMod.natCast_zmod_val] using
          (ZMod.natCast_eq_zero_iff u.val p).mpr h)
      · intro d e hde
        constructor
        · intro h
          have hz := (ZMod.natCast_eq_zero_iff _ p).mpr h
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val] at hz
          apply ha
          refine ⟨2*(d : ZMod p), ?_⟩
          rw [← hu, hde, Nat.cast_mul]
          linear_combination -(2*(d : ZMod p))*hz
        · intro h
          have hz := (ZMod.natCast_eq_zero_iff _ p).mpr h
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val] at hz
          apply ha
          refine ⟨(e : ZMod p), ?_⟩
          rw [← hu, hde, Nat.cast_mul]
          linear_combination -(e : ZMod p)*hz

/-- Any finite set of primes can be avoided simultaneously, with the parameter itself prime. -/
theorem finite_sieve {k : ℕ} (ho : Odd k) (hs : Squarefree k)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (N : ℕ) :
    ∃ q > N, q.Prime ∧ ∀ p ∈ S, ∀ d e : ℕ, k = d*e →
      ¬p ∣ 2*d + e*q ∧ ¬p ∣ 2*d*q + e := by
  classical
  have localAvoid := (admissible_iff k).mpr ⟨ho, hs⟩
  let w (p : ℕ) := if hp : p.Prime then (localAvoid p hp).choose else 0
  have hw (p : ℕ) (hp : p.Prime) : ¬p ∣ w p ∧ ∀ d e : ℕ, k = d*e →
      ¬p ∣ 2*d + e*w p ∧ ¬p ∣ 2*d*w p + e := by
    simpa [w, hp] using (localAvoid p hp).choose_spec
  obtain ⟨a, ha⟩ := Nat.chineseRemainderOfFinset w id S
    (fun p h => (hS p h).ne_zero)
    (fun p hp q hq hne => (Nat.coprime_primes (hS p hp) (hS q hq)).mpr hne)
  let M := S.prod id
  have hM : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).ne_zero
  have hcop : a.Coprime M := Nat.coprime_prod_right_iff.mpr fun p hp =>
    ((hS p hp).coprime_iff_not_dvd.mpr (mt ((ha p hp).dvd_iff dvd_rfl).mp
      (hw p (hS p hp)).1)).symm
  obtain ⟨q, hqN, hq, hqa⟩ := Nat.forall_exists_prime_gt_and_modEq N hM hcop
  refine ⟨q, hqN, hq, ?_⟩
  intro p hp d e hde
  have hpM : p ∣ M := Finset.dvd_prod_of_mem id hp
  have hqw : q ≡ w p [MOD p] := (hqa.of_dvd hpM).trans (ha p hp)
  obtain ⟨h₁, h₂⟩ := (hw p (hS p hp)).2 d e hde
  exact ⟨mt (((hqw.mul_left e).add_left (2*d)).dvd_iff dvd_rfl).mp h₁,
    mt (((hqw.mul_left (2*d)).add_right e).dvd_iff dvd_rfl).mp h₂⟩

/-- The finite-sieve version of A295124 holds at every positive factor count. -/
theorem rough_divisor_values (r N : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    ∃ K > N, Odd K ∧ Squarefree K ∧ K.primeFactorsList.length = r+1 ∧
      ∀ d : ℕ, d ∣ K → ∀ p ∈ S, ¬p ∣ 2*d + K/d := by
  obtain ⟨k, ho, hs, hlen, _⟩ := OMA.R_oeis_a295124_R1.seed 1 (by decide) r
  obtain ⟨q, hbig, hq, havoid⟩ := finite_sieve ho hs S hS (max (max k 2) N)
  have hk := ho.pos
  have hkq : k < q := by omega
  have hcop := (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk hkq)).symm
  refine ⟨k*q, lt_of_lt_of_le (by omega : N < q) (Nat.le_mul_of_pos_left q hk),
    ho.mul (hq.odd_of_ne_two (by omega)), (Nat.squarefree_mul hcop).mpr ⟨hs, hq.prime.squarefree⟩,
    by rw [OMA.R_oeis_a295124_R1.length_mul_prime hk hq, hlen], ?_⟩
  intro d hd p hp
  rcases OMA.R_oeis_a295124_R1.split_divisor hq hd with h | ⟨e, he, rfl⟩
  · have dp := Nat.pos_of_dvd_of_pos h hk
    obtain ⟨e, hde⟩ := h
    rw [show k*q/d = e*q by rw [hde, Nat.mul_assoc, Nat.mul_div_cancel_left _ dp]]
    exact (havoid p hp d e hde).1
  · have ep := Nat.pos_of_dvd_of_pos he hk
    obtain ⟨b, heb⟩ := he
    rw [show k*q/(q*e) = b by
      rw [show k*q = (q*e)*b by rw [heb]; ring, Nat.mul_div_cancel_left _ (Nat.mul_pos hq.pos ep)]]
    simpa [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using (havoid p hp e b heb).2

theorem large_prime_avoidance : OMA.R_oeis_a295124_R1.H1 := by
  intro k ho hs p hp _
  exact (admissible_iff k).mpr ⟨ho, hs⟩ p hp

theorem original_of_simultaneous_primes (h : OMA.R_oeis_a295124_R1.H2) :
    type_of% @OMA.S_oeis_a295124.main :=
  OMA.R_oeis_a295124_R1.main large_prime_avoidance h

end A295124Local

theorem OMA.solution : OMA.R_oeis_a295124_R1.H1 :=
  A295124Local.large_prime_avoidance
