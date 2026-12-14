import Mathlib

namespace PM411
open Finset

theorem deficit_mono {k a b : ℕ} {f g : Fin k → ℕ}
    (hfg : ∀ i, f i ≤ g i) (hpos : ∀ i, 0 < g i)
    (hdef : 2*((∏ i, f i)*b + 1) < 3*((∏ i, (f i - 1))*a))
    (heq : 3*((∏ i, (g i - 1))*a) = 2*((∏ i, g i)*b + 1)) : False := by
  have hc : (∏ i, (f i - 1)) * (∏ i, g i) ≤ (∏ i, f i) * (∏ i, (g i - 1)) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_le_prod
    intro i _
    rw [Nat.sub_mul, Nat.mul_sub, one_mul, mul_one]
    exact Nat.sub_le_sub_left (hfg i) _
  have hp : 0 < ∏ i, g i := prod_pos fun i _ => hpos i
  have hh : (∏ i, f i) ≤ (∏ i, g i) := prod_le_prod fun i _ => hfg i
  have h₁ := Nat.mul_lt_mul_of_pos_right hdef hp
  have h₂ := Nat.mul_le_mul_left (3*a) hc
  have h₃ := congrArg (fun z => z * ∏ i, f i) heq
  nlinarith only [h₁, h₂, h₃, hh]

theorem ordered_prod {k : ℕ} {S : Finset ℕ} (hk : S.card = k) (f : ℕ → ℕ) :
    (∏ i, f (S.orderEmbOfFin hk i)) = ∏ t ∈ S, f t := by
  have hi : (univ.image (S.orderEmbOfFin hk)) = S := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      exact S.orderEmbOfFin_mem hk i
    · rw [card_image_of_injective _ (S.orderEmbOfFin hk).injective, card_univ,
          Fintype.card_fin, hk]
  exact (prod_image (f := f) (S.orderEmbOfFin hk).injective.injOn).symm.trans
    (congrArg (fun T => ∏ i ∈ T, f i) hi)

def smallShape (q : ℕ) : Prop :=
  q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23 ∨ q = 29 ∨ q = 31 ∨
  q = 37 ∨ q = 41 ∨ q = 43 ∨ q = 47 ∨ 53 ≤ q

theorem small_shape (q : ℕ) (hp : q.Prime) (h5 : 5 ≤ q) (h₅ : q ≠ 5) (h₇ : q ≠ 7) :
    smallShape q := by
  unfold smallShape
  by_cases hq : q < 53
  · have hx : ∀ i : Fin 53, i.val.Prime → 5 ≤ i.val → i.val ≠ 5 → i.val ≠ 7 →
        i.val = 11 ∨ i.val = 13 ∨ i.val = 17 ∨ i.val = 19 ∨ i.val = 23 ∨
        i.val = 29 ∨ i.val = 31 ∨ i.val = 37 ∨ i.val = 41 ∨ i.val = 43 ∨
        i.val = 47 ∨ 53 ≤ i.val := by decide +kernel
    exact hx ⟨q,hq⟩ hp h5 h₅ h₇
  · omega

theorem prod8 (p : Fin 8 → ℕ) :
    (∏ i, p i) = p 0 * (p 1 * (p 2 * (p 3 * (p 4 * (p 5 * (p 6 * p 7)))))) := by
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  rfl


theorem ordered_1297 (q : Fin 8 → ℕ) (hmono : StrictMono q)
    (hs : ∀ i, smallShape (q i)) (hpos : ∀ i, 0 < q i)
    (hnd : ∀ i j, ¬ q i ∣ q j - 1)
    (heq : 3*((∏ i, (q i - 1))*1296) = 2*((∏ i, q i)*1297 + 1)) : False := by
  have h01 : q 0 < q 1 := hmono (by decide)
  have h12 : q 1 < q 2 := hmono (by decide)
  have h23 : q 2 < q 3 := hmono (by decide)
  have h34 : q 3 < q 4 := hmono (by decide)
  have h45 : q 4 < q 5 := hmono (by decide)
  have h56 : q 5 < q 6 := hmono (by decide)
  have h67 : q 6 < q 7 := hmono (by decide)
  have ha : q 0 = 11 := by
    by_contra h
    have a0 : 13 ≤ q 0 := by have := hs 0; unfold smallShape at this; omega
    have a1 : 17 ≤ q 1 := by have := hs 1; unfold smallShape at this; omega
    have a2 : 19 ≤ q 2 := by have := hs 2; unfold smallShape at this; omega
    have a3 : 23 ≤ q 3 := by have := hs 3; unfold smallShape at this; omega
    have a4 : 29 ≤ q 4 := by have := hs 4; unfold smallShape at this; omega
    have a5 : 31 ≤ q 5 := by have := hs 5; unfold smallShape at this; omega
    have a6 : 37 ≤ q 6 := by have := hs 6; unfold smallShape at this; omega
    have a7 : 41 ≤ q 7 := by have := hs 7; unfold smallShape at this; omega
    apply deficit_mono (f := ![13,17,19,23,29,31,37,41]) _ hpos _ heq
    · intro i
      fin_cases i <;> simp <;> omega
    · rw [prod8, prod8]
      decide +kernel
  have hne (i : Fin 8) : q i ≠ 23 := by
    intro h
    have hn := hnd 0 i
    rw [ha,h] at hn
    exact hn (by decide)
  have hb : 13 ≤ q 1 := by have := hs 1; unfold smallShape at this; omega
  have hc : 17 ≤ q 2 := by have := hs 2; unfold smallShape at this; omega
  have hd : 19 ≤ q 3 := by have := hs 3; unfold smallShape at this; omega
  have he : 29 ≤ q 4 := by have h := hne 4; have := hs 4; unfold smallShape at this; omega
  have hf : q 5 = 31 := by
    by_contra h
    have a5 : 37 ≤ q 5 := by have := hs 5; unfold smallShape at this; omega
    have a6 : 41 ≤ q 6 := by have := hs 6; unfold smallShape at this; omega
    have a7 : 43 ≤ q 7 := by have := hs 7; unfold smallShape at this; omega
    apply deficit_mono (f := ![11,13,17,19,29,37,41,43]) _ hpos _ heq
    · intro i
      fin_cases i <;> simp <;> omega
    · rw [prod8, prod8]
      decide +kernel
  have e4 : q 4 = 29 := by have := hs 4; unfold smallShape at this; omega
  have e3 : q 3 = 19 := by have h := hne 3; have := hs 3; unfold smallShape at this; omega
  have e2 : q 2 = 17 := by have := hs 2; unfold smallShape at this; omega
  have e1 : q 1 = 13 := by have := hs 1; unfold smallShape at this; omega
  have hg : 37 ≤ q 6 := by have := hs 6; unfold smallShape at this; omega
  have hh : q 7 < 53 := by
    by_contra! h
    apply deficit_mono (f := ![11,13,17,19,29,31,37,53]) _ hpos _ heq
    · intro i
      fin_cases i <;> simp <;> omega
    · rw [prod8, prod8]
      decide +kernel
  have h6 : q 6 = 37 ∨ q 6 = 41 ∨ q 6 = 43 ∨ q 6 = 47 := by
    have := hs 6
    unfold smallShape at this
    omega
  rw [prod8, prod8] at heq
  rcases h6 with h | h | h | h <;>
    simp only [ha, e1, e2, e3, e4, hf, h] at heq <;> omega

theorem no_nine_1297 {S : Finset ℕ} (hs : S.card = 9)
    (hp : ∀ q ∈ S, q.Prime ∧ 5 ≤ q)
    (hnd : ∀ q ∈ S, ∀ r ∈ S, ¬ q ∣ r - 1)
    (heq : 3*(∏ q ∈ S, (q-1)) = 2*((∏ q ∈ S, q)+1))
    (h₅ : 5 ∉ S) (h₇ : 7 ∉ S) (hmem : 1297 ∈ S) : False := by
  let T := S.erase 1297
  have ht : T.card = 8 := by
    rw [show T = S.erase 1297 from rfl, card_erase_of_mem hmem, hs]
  let q := T.orderEmbOfFin ht
  have hm (i : Fin 8) : q i ∈ S := mem_of_mem_erase (T.orderEmbOfFin_mem ht i)
  apply ordered_1297 q q.strictMono
  · intro i
    exact small_shape _ (hp _ (hm i)).1 (hp _ (hm i)).2
      (fun h => h₅ (h ▸ hm i)) (fun h => h₇ (h ▸ hm i))
  · exact fun i => (hp _ (hm i)).1.pos
  · exact fun i j => hnd _ (hm i) _ (hm j)
  · have p₁ : (∏ i, (q i - 1)) * 1296 = ∏ x ∈ S, (x - 1) :=
      (congrArg (· * 1296) (ordered_prod ht (fun x => x - 1))).trans
        (prod_erase_mul S (fun x => x - 1) hmem)
    have p₂ : (∏ i, q i) * 1297 = ∏ x ∈ S, x :=
      (congrArg (· * 1297) (ordered_prod ht (fun x => x))).trans
        (prod_erase_mul S (fun x => x) hmem)
    rw [p₁, p₂]
    exact heq

end PM411

theorem main_result (S : Finset ℕ) (hc : S.card = 9)
    (hp : ∀ p ∈ S, p.Prime ∧ 5 ≤ p)
    (hs : ¬(5 ∈ S) ∧ ¬(7 ∈ S) ∧ 37 ∈ S ∧ 1297 ∈ S) :
    3 * (∏ p ∈ S, (p-1)) ≠ 2 * ((∏ p ∈ S, p) + 1) := by
  intro he
  have hd : ∀ p ∈ S, ∀ q ∈ S, ¬ p ∣ q-1 := by
    intro p hpS q hqS h
    have hp' := hp p hpS
    have hprod : p ∣ ∏ r ∈ S, (r-1) :=
      dvd_trans h (Finset.dvd_prod_of_mem (fun r : ℕ => r-1) hqS)
    have hfull : p ∣ 2 * ((∏ r ∈ S, r) + 1) := by
      rw [← he]
      exact dvd_mul_of_dvd_right hprod _
    rcases hp'.1.dvd_mul.mp hfull with htwo | hsum
    · have := Nat.le_of_dvd (by decide : 0 < 2) htwo
      omega
    · have hm : p ∣ ∏ r ∈ S, r := Finset.dvd_prod_of_mem (fun r : ℕ => r) hpS
      have h1 : p ∣ 1 := (Nat.dvd_add_right hm).mp hsum
      have := Nat.le_of_dvd Nat.one_pos h1
      omega
  exact PM411.no_nine_1297 hc hp hd he hs.1 hs.2.1 hs.2.2.2

#print axioms main_result
