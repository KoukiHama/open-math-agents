import OMAReductions.R_bb6_like_bmo1_R1_H2_R1

-- Source: https://arxiv.org/abs/2610.22603 Appendix A.2 (D transitions)
-- Credit: @djinyus for the formulation of the local rules.

section
open OMA.S_bb6_like_bmo1

abbrev ones i := List.replicate i true
abbrev blanks i := List.replicate i false
abbrev pairs i := (List.replicate i [false,true]).flatten
abbrev base a l := pairs a ++ blanks l

def At n q L (R : List Bool) :=
  run n = some ⟨q, L, R.headD false, R.tail⟩

def D n a b w := ∃ l r, At n .D (ones b ++ base a l) (true :: (ones w ++ blanks r))

variable {n : ℕ} {L R : List Bool}

lemma go {c d} (h : run n = some c) (e : step c = some d) : run (n+1) = some d := by
  simp [run, h, e]

lemma leftD (k) (h : At n .D (ones (2*k+1) ++ L) (true :: R)) :
    ∃ m ≥ n, At m .D (true :: L) (true :: (pairs k ++ R)) := by
  induction k generalizing n R with
  | zero => exact ⟨n, by omega, h⟩
  | succ k ih =>
    obtain ⟨m,hm,g⟩ := ih (R := false :: true :: R) (go (go h rfl) rfl)
    exact ⟨m, by omega, by simpa [pairs, List.replicate_succ'] using g⟩

lemma rightA (k j) (h : At n .A (ones j ++ L) (pairs k ++ R)) :
    ∃ m ≥ n, At m .A (ones (2*k+j) ++ L) R := by
  induction k generalizing n j with
  | zero => exact ⟨n, by omega, by rwa [Nat.zero_add]⟩
  | succ k ih =>
    obtain ⟨m,hm,g⟩ := ih (j+2) (go (go h rfl) rfl)
    exact ⟨m, by omega, by convert g using 3; omega⟩

lemma leftC (a l r k j) (h : At n .C (ones (k+1) ++ base a l) (true :: (ones j ++ blanks r))) :
    ∃ m ≥ n, D m a 1 (k+j) := by
  induction k generalizing n j with
  | zero =>
    refine ⟨n+4, by omega, if a = 0 then l-1+1 else l, r, ?_⟩
    rw [Nat.zero_add]
    rcases a with _|_ <;> cases l <;> exact go (go (go (go h rfl) rfl) rfl) rfl
  | succ k ih =>
    obtain ⟨m,hm,g⟩ := ih (j+1) (go h rfl)
    exact ⟨m, by omega, Nat.succ_add k j ▸ g⟩

lemma finish {n} (a l r w j) (h : At n .A (ones (j+1) ++ base a l) (ones w ++ blanks r)) :
    ∃ m ≥ n, (w ≤ 1 → D m a 1 (j+2*w)) ∧ (2 ≤ w → D m a (j+2) (w-2)) := by
  match w with
  | 0 =>
    obtain ⟨m,hm,g⟩ := leftC a l (r-2+1) j 0 (by rcases r with _|_|_ <;> exact go (go h rfl) rfl)
    exact ⟨m, by omega, fun _ => g, by omega⟩
  | 1 =>
    obtain ⟨m,hm,g,-⟩ := finish a l (r-1) 0 (j+2) (by cases r <;> exact go (go h rfl) rfl)
    exact ⟨m, by omega, fun _ => g (by omega), by omega⟩
  | w+2 => exact ⟨n+1, by omega, by omega, fun _ => ⟨l, r, go h rfl⟩⟩

lemma cross (k a l r w b) (h : At n .D (true :: L) (true :: (pairs k ++ (ones w ++ blanks r))))
    (hz : L.headD false = false) (ht : L.tail = ones b ++ base a l) :
    ∃ m > n, (w ≤ 1 → D m a 1 (2*k+2*w+2+b)) ∧ (2 ≤ w → D m a (2*(k+1)+b+2) (w-2)) := by
  obtain ⟨m,hm,g⟩ := rightA (k+1) (b+1) (L := base a l) (R := ones w ++ blanks r)
    (go (go (go h rfl) rfl) (by simp_all [step, table]; exact ⟨rfl, rfl⟩))
  obtain ⟨s,hs,f⟩ := finish a l r w (2*(k+1)+b) g
  exact ⟨s, by omega, by convert f.1 using 2; omega, f.2⟩

theorem OMA.solution : OMA.R_bb6_like_bmo1_R1_H2_R1.H1 := by
  intro n a k w ⟨l,r,h⟩
  simp only [List.append_assoc] at h ⊢
  obtain ⟨m,hm,g⟩ := leftD k h
  obtain _|a := a
  · obtain ⟨s,hs,f,t⟩ := cross k 0 (l-1) r w 0 g (by cases l <;> rfl) (by cases l <;> rfl)
    exact ⟨s, by omega, fun _ => f, fun _ => t, by omega, by omega⟩
  · obtain ⟨s,hs,f,t⟩ := cross k a l r w 1 g rfl rfl
    exact ⟨s, by omega, by omega, by omega, fun _ => f, fun _ => t⟩

end
