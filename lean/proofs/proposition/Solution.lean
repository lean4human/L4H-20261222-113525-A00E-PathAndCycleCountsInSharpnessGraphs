import Target
import Mathlib

open SimpleGraph

def ZhanCount.isSmall {A B : Type} : A ⊕ B → Bool
  | .inl _ => true
  | .inr _ => false

def ZhanCount.isLarge {A B : Type} (u : A ⊕ B) : ℕ := if ZhanCount.isSmall u then 0 else 1

private theorem ZhanCount.walk_bound {A B : Type} {G : SimpleGraph (A ⊕ B)}
    (hG : ∀ u v, G.Adj u v → ZhanCount.isSmall u = true ∨ ZhanCount.isSmall v = true)
    {u v : A ⊕ B} (P : G.Walk u v) :
    P.support.length + 1 ≤ 2 * P.support.countP ZhanCount.isSmall +
      ZhanCount.isLarge u + ZhanCount.isLarge v := by
  induction P with
  | @nil a => cases a <;> simp [ZhanCount.isSmall, ZhanCount.isLarge]
  | @cons u w v h P ih =>
    have hparts := hG u w h
    simp only [Walk.support_cons, List.length_cons, List.countP_cons]
    cases u <;> cases w <;> simp [ZhanCount.isSmall, ZhanCount.isLarge] at ih hparts ⊢ <;> omega

private theorem ZhanCount.mem_smallPart {k : ℕ} (v : Fin k ⊕ Fin (2*k+1)) :
    v ∈ ZhanLongest.smallPart k ↔ ZhanCount.isSmall v = true := by
  cases v <;> simp [ZhanLongest.smallPart, ZhanCount.isSmall]

private theorem ZhanCount.support_card_of_nodup {k : ℕ} (xs : List (Fin k ⊕ Fin (2*k+1)))
    (h : xs.Nodup) :
    (xs.toFinset ∩ ZhanLongest.smallPart k).card = xs.countP ZhanCount.isSmall := by
  have he : xs.toFinset ∩ ZhanLongest.smallPart k = xs.toFinset.filter (fun u => ZhanCount.isSmall u = true) := by
    ext u
    simp [ZhanCount.mem_smallPart]
  rw [he, h.card_eq_countP]
  simp

private theorem ZhanCount.sharp_adj {k : ℕ} (hk : 2 ≤ k) (added : Bool)
    (u v : Fin k ⊕ Fin (2*k+1)) (huv : (ZhanLongest.sharpGraph k hk added).Adj u v) :
    ZhanCount.isSmall u = true ∨ ZhanCount.isSmall v = true := by
  cases u <;> cases v <;> simp [ZhanCount.isSmall]
  cases added <;> simp [ZhanLongest.sharpGraph, SimpleGraph.edge_adj] at huv

theorem wishpool_solution : wishpool_target_prop := by
  intro k hk added
  dsimp only
  have hG := ZhanCount.sharp_adj hk added
  constructor
  · intro u v P hP
    rw [List.toFinset_card_of_nodup hP.support_nodup,
      ZhanCount.support_card_of_nodup _ hP.support_nodup]
    have h := ZhanCount.walk_bound hG P
    have hlarge (x : Fin k ⊕ Fin (2*k+1)) : ZhanCount.isLarge x ≤ 1 := by
      cases x <;> simp [ZhanCount.isSmall, ZhanCount.isLarge]
    have := hlarge u
    have := hlarge v
    omega
  · intro v C hC
    have htailNodup := hC.support_nodup
    have hs : C.support.tail.toFinset = C.support.toFinset := by
      ext u
      simp only [List.mem_toFinset]
      constructor
      · exact List.mem_of_mem_tail
      · intro hu
        rw [← C.cons_tail_support] at hu
        rcases List.mem_cons.mp hu with rfl | hu
        · rw [← C.support_tail_of_not_nil hC.not_nil]
          exact C.tail.end_mem_support
        · exact hu
    rw [← hs, List.toFinset_card_of_nodup htailNodup,
      ZhanCount.support_card_of_nodup _ htailNodup]
    have h := ZhanCount.walk_bound hG C
    let xs := C.support.tail
    have he : C.support = v :: xs := C.cons_tail_support.symm
    have hh : (v :: xs).length + 1 ≤
        2 * (v :: xs).countP ZhanCount.isSmall + ZhanCount.isLarge v + ZhanCount.isLarge v :=
      he ▸ h
    change xs.length ≤ 2 * xs.countP ZhanCount.isSmall
    cases v <;> simp only [List.length_cons, List.countP_cons, ZhanCount.isSmall,
      ZhanCount.isLarge, Bool.false_eq_true, ite_false, ite_true] at hh <;> omega
