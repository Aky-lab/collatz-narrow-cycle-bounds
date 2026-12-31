set_option exponentiation.threshold 512 in
private theorem pressure_log_cost (b : Nat) (lb : 398≤b) :
    (128*b)^25 < 2^b := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le lb
  clear lb
  induction t with
  | zero => decide
  | succ t ih =>
    let b := 398+t
    have hb : 398≤b := Nat.le_add_right ..
    change (128*b)^25 < 2^b at ih
    change (128*(b+1))^25 < 2^(b+1)
    have step : 40*(128*(b+1)) ≤ 41*(128*b) := by omega
    have pay := Nat.pow_le_pow_left step 25
    rw [Nat.mul_pow 40,Nat.mul_pow 41] at pay
    apply Nat.lt_of_mul_lt_mul_left (a:=40^25)
    refine Nat.lt_of_le_of_lt pay ?_
    rw [Nat.pow_succ 2, Nat.mul_comm (2^b),← Nat.mul_assoc]
    exact Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (show 41^25 ≤ 40^25*2 by decide))
      (Nat.mul_lt_mul_of_pos_left ih (by decide))

private theorem pressure_bit_cap (j N b : Nat) (bound : 3^j≤6*N)
    (room : N^5≤2^b) : 5*j≤13+b := by
  have step := Nat.pow_le_pow_left (Nat.le_trans
    (Nat.pow_le_pow_left (by decide : 2≤3) j) bound) 5
  rw [←Nat.pow_mul,Nat.mul_pow] at step
  have endp := Nat.le_trans step (Nat.mul_le_mul (by decide : 6^5≤2^13) room)
  rw [← Nat.pow_add] at endp
  exact Nat.le_of_not_gt fun h => Nat.not_le.mpr
    (Nat.pow_lt_pow_right (by decide : 1<2) (by omega : 13+b<j*5)) endp

private theorem pressure_rank_cost (K G d z b : Nat) (dp : 0<d)
    (di : d+1≤2*b) (zi : z≤3*b)
    (count : K ≤ 4*d + 2*z + 4*(d+1)*(1+2*G/K)*2^d) :
    K^2 ≤ 32*b*(2^d*max K G) := by
  let L := max K G
  have kL : K≤L := Nat.le_max_left ..
  have gL : G≤L := Nat.le_max_right ..
  have rank : (1+2*G/K)*K≤3*L := by
    have h := Nat.div_mul_le_self (2*G) K
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have co : 4*(d+1)≤8*b := by omega
  have short : (4*d+2*z)*K≤7*b*(2^d*L) := calc
    _ ≤ 14*b*L := Nat.mul_le_mul (by omega) kL
    _ = 7*b*(2*L) := by rw [←Nat.mul_assoc,Nat.mul_right_comm (7:Nat) b 2]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (show 2^1≤2^d from Nat.pow_le_pow_right (by decide) dp))
  have long : 4*(d+1)*(1+2*G/K)*2^d*K≤24*b*(2^d*L) := calc
    _ = 4*(d+1)*((1+2*G/K)*K)*2^d := by
      rw [Nat.mul_right_comm _ (2^d) K,Nat.mul_assoc (4*(d+1))]
    _ ≤ 8*b*(3*L)*2^d := Nat.mul_le_mul_right _ (Nat.mul_le_mul co rank)
    _ = _ := by
      rw [←Nat.mul_assoc (8*b),Nat.mul_right_comm (8:Nat) b 3,
        Nat.mul_assoc (8*3*b),Nat.mul_comm L (2^d)]
  have out := Nat.mul_le_mul_right K count
  rw [Nat.add_mul] at out
  rw [Nat.pow_two, Nat.mul_assoc (32:Nat)]
  rw [Nat.mul_assoc (7:Nat)] at short
  rw [Nat.mul_assoc (24:Nat)] at long
  change _ ≤ 32*(b*(2^d*L))
  omega

set_option exponentiation.threshold 512 in
private theorem pressure_rank_root (K L d : Nat) (small : L^5≤K^6)
    (size : 3^d≤6*L) : (2^d*L)^150≤4^150*K^294 := by
  have c : (2^d)^30 ≤ 6^19*L^19 := calc
    _ = (2^30)^d := by rw [←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm d]
    _ ≤ (3^19)^d := Nat.pow_le_pow_left (by decide) d
    _ = (3^d)^19 := by rw [←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm d]
    _ ≤ (6*L)^19 := Nat.pow_le_pow_left size _
    _ = _ := Nat.mul_pow ..
  rw [Nat.mul_pow,show 150=30*5 by decide,Nat.pow_mul (2^d)]
  refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left c 5)) ?_
  rw [Nat.mul_pow (6^19),←Nat.pow_mul,←Nat.pow_mul,
      Nat.mul_assoc,←Nat.pow_add,show 19*5+30*5=5*49 by decide,Nat.pow_mul L]
  exact Nat.mul_le_mul (by decide) (by
    rw [show 294=6*49 by decide,Nat.pow_mul K]
    exact Nat.pow_le_pow_left small _)

set_option exponentiation.threshold 512 in
/-- Finite consequence of the adjacent curvature count. The three
premises beyond the period cutoff are the two logarithmic lengths and
the count of available histories. No irrationality estimate is used. -/
theorem pressure_curvature_gap (K G d z : Nat) (kb : 2^398≤K)
    (dp : 0<d) (depth : 3^d≤6*G) (flat : 3^z≤6*(K*G))
    (count : K ≤ 4*d + 2*z + 4*(d+1)*(1+2*G/K)*2^d) :
    K^6 < G^5 := by
  apply Nat.lt_of_not_ge
  intro small
  have kp : 0<K := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) kb
  let b := K.log2
  have lb : 398≤b := (Nat.le_log2 (Nat.ne_of_gt kp)).mpr kb
  have up (n : Nat) : K^n≤2^((b+1)*n) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_log2_self) _
  have di : d+1≤2*b := by
    have h := pressure_bit_cap _ _ _ depth (Nat.le_trans small (up 6))
    omega
  have zi : z≤3*b := by
    have pair : (K*G)^5≤K^11 := by
      rw [Nat.mul_pow,show 11=5+6 by decide,Nat.pow_add]
      exact Nat.mul_le_mul_left _ small
    have h := pressure_bit_cap _ _ _ flat (Nat.le_trans pair (up 11))
    omega
  have lsmall : (max K G)^5≤K^6 := by
    rcases Nat.le_total K G with h|h
    · rwa [Nat.max_eq_right h]
    · rw [Nat.max_eq_left h]; exact Nat.pow_le_pow_right kp (by decide)
  have pay := pressure_rank_cost K G d z b dp di zi count
  have rad := pressure_rank_root K _ d lsmall (Nat.le_trans depth
    (Nat.mul_le_mul_left 6 (Nat.le_max_right ..)))
  have big := Nat.pow_le_pow_left pay 150
  rw [←Nat.pow_mul,Nat.mul_pow] at big
  have lim := Nat.le_trans big (Nat.mul_le_mul_left _ rad)
  rw [←Nat.mul_assoc,←Nat.mul_pow,Nat.mul_right_comm 32 b 4] at lim
  have h := Nat.lt_of_lt_of_le (pressure_log_cost b lb)
    (Nat.log2_self_le (Nat.ne_of_gt kp))
  have c := Nat.pow_lt_pow_left h (by decide : 6≠0)
  rw [←Nat.pow_mul] at c
  have contra := Nat.mul_lt_mul_of_pos_right c (Nat.pow_pos (n:=294) kp)
  rw [←Nat.pow_add] at contra
  exact Nat.not_le.mpr contra lim

#print axioms pressure_curvature_gap
