import OMAStatements.S_mo_429458

noncomputable section

namespace SphericalCounterexample
open MeasureTheory Set OMA.S_mo_429458 unitInterval
abbrev Fun := C(ℝ×ℝ,ℝ)
abbrev ε : ℝ := 1/10000

theorem well (f:Fun) : IntegrableOn (fun p:ℝ×ℝ=>2*p.1*f p) square (volume.prod volume) :=
  ContinuousOn.integrableOn_compact isCompact_Icc (by fun_prop)

def L : Fun→ₗ[ℝ] ℝ where
  toFun f := avg f
  map_add' f g := by
    simp only [avg,ContinuousMap.add_apply,mul_add]; exact integral_add (well f) (well g)
  map_smul' c f := by
    simp [avg,mul_left_comm (2*_) c,integral_const_mul]

theorem mono {f g:Fun} (h:∀p∈square,f p≤g p) : L f≤L g :=
  setIntegral_mono_on (well f) (well g) measurableSet_Icc fun p hp=>
    mul_le_mul_of_nonneg_left (h p hp) (mul_nonneg zero_le_two hp.1.1)

def mon (i j:ℕ) : Fun := ⟨fun p=>p.1^i*p.2^j,by fun_prop⟩
theorem moment (i j:ℕ) : L (mon i j)=2/(i+2)/(j+1) := by
  have k (n:ℕ) : ∫x in Icc (0:ℝ) 1,x^n=1/(n+1) := by
    simp [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le]
  change ∫p in square,2*p.1*(p.1^i*p.2^j) ∂(volume.prod volume)=_
  simp_rw [show ∀p:ℝ×ℝ,2*p.1*(p.1^i*p.2^j)=2*p.1^(i+1)*p.2^j from fun p=>by ring]
  rw [square,←Icc_prod_Icc,setIntegral_prod_mul (fun x:ℝ=>2*x^(i+1)) (fun y:ℝ=>y^j),integral_const_mul,k,k]
  push_cast; ring

theorem rad (T:Triangle) (p:ℝ×ℝ) : 1≤radius T p :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))
def W (T:Triangle) (k:ℕ) : Fun :=
  ⟨fun p=>1/radius T p^k,continuous_const.div (by unfold radius px py; fun_prop)
    fun p=>pow_ne_zero _ (zero_lt_one.trans_le (rad T p)).ne'⟩

theorem rationalBounds {r u:ℝ} (hr:1≤r) (e:u=r^2-1) :
    (1-3/2*u≤1/r^3 ∧ 1/r^3≤1-3/2*u+3*u^2) ∧
    (1-2*u≤1/r^4 ∧ 1/r^4≤1-2*u+3*u^2) := by
  obtain ⟨s,hs,rfl⟩ := exists_nonneg_add_of_le hr
  have a (n:ℕ) : 0<(1+s)^n := by positivity
  simp only [e,le_div_iff₀ (a _),div_le_iff₀ (a _)]
  constructor <;> constructor <;> apply sub_nonneg.mp <;> ring_nf <;> positivity

theorem meanBounds (c h:ℝ) (hc:c∈I) (hh:h∈I) :
    let r := ε*(1+c+c^2+h^2)/6
    let z := 1-3/2*r
    let w := 1+12*ε^2-3/2*r
    let v := 1-2*r
    let N := normSq (centroid ⟨1/100,c,h⟩)
    (1/100*((1-4*ε)*((1+c)/3))/w)^2+(1/100*((1-4*ε)*(h/3))/w)^2+(v/w)^2≤N ∧
    N≤(1/100*((1+c)/3)/z)^2+(1/100*(h/3)/z)^2+((1+12*ε^2-2*r)/z)^2 := by
  intro r z w v N
  let T:Triangle := ⟨1/100,c,h⟩
  let X := mon 1 0+(c-1) • mon 1 1
  let Y := h • mon 1 1
  let M := mon 2 0+(2*(c-1)) • mon 2 1+((c-1)^2+h^2) • mon 2 2
  let R := ε • M
  have eX p : X p=px c p := by simp [X,mon,px]; ring
  have eY p : Y p=py h p := by simp [Y,mon,py]; ring
  have eR p : R p=ε*(px c p^2+py h p^2) :=
    congrArg (ε*·) (show M p=_ by simp [M,mon,px,py]; ring)
  have B p (hp:p∈square) : px c p∈I ∧ py h p∈I := by
    have s : p.1∈I := ⟨hp.1.1,hp.2.1⟩
    have t : p.2∈I := ⟨hp.1.2,hp.2.2⟩
    refine ⟨mul_mem s ⟨?_,?_⟩,mul_mem (mul_mem s hh) t⟩ <;> nlinarith [hc.1,hc.2,t.1,t.2]
  have e p : R p=radius T p^2-1 := by
    rw [eR,radius,Real.sq_sqrt (by positivity)]; norm_num [T,ε]
  have zw p := rationalBounds (rad T p) (e p)
  have u p (hp:p∈square) : R p≤2*ε := by
    have ⟨a,b⟩ := B p hp
    rw [eR]; unfold ε; nlinarith [a.1,a.2,b.1,b.2]
  have A (f:Fun) (k:ℝ) (H:∀p∈square,1-k*R p≤f p ∧ f p≤1-k*R p+3*R p^2) :
      1-k*r≤L f ∧ L f≤1+12*ε^2-k*r := by
    have LR : L R=r := by simp [R,M,r,moment]; ring
    have l (b:ℝ) : L (b • mon 0 0-k • R)=b-k*r := by simp [moment,LR]
    have ev (b p) : (b • mon 0 0-k • R) p=b-k*R p := by simp [mon]
    refine ⟨(l 1).ge.trans (mono fun p hp=>(ev 1 p).trans_le (H p hp).1),
      (mono (g:=(1+12*ε^2) • mon 0 0-k • R) fun p hp=>?_).trans (l _).le⟩
    have : 0≤R p := by rw [e]; nlinarith [rad T p]
    rw [ev]; linarith [(H p hp).2,pow_le_pow_left₀ this (u p hp) 2]
  have ⟨z1,z2⟩ := A (W T 3) (3/2) fun p _=>(zw p).1
  have ⟨v1,v2⟩ := A (W T 4) 2 fun p _=>(zw p).2
  have axis (f:Fun) (pos:∀p∈square,0≤f p) : (1-4*ε)*L f≤L (W T 4*f) ∧ L (W T 4*f)≤L f :=
    ⟨(map_smul L (1-4*ε) f).ge.trans (mono fun p hp=>mul_le_mul_of_nonneg_right
      ((by linarith [u p hp] : 1-4*ε≤1-2*R p).trans (zw p).2.1) (pos p hp)),
    mono fun p hp=>mul_le_of_le_one_left (pos p hp) (div_le_one_of_le₀ (one_le_pow₀ (rad T p)) (by positivity))⟩
  have ⟨a1,a2⟩ := axis X fun p hp=>(B p hp).1.1.trans_eq (eX p).symm
  have ⟨b1,b2⟩ := axis Y fun p hp=>(B p hp).2.1.trans_eq (eY p).symm
  rw [show L X=(1+c)/3 by simp [X,moment]; ring] at a1 a2
  rw [show L Y=h/3 by simp [Y,moment]; ring] at b1 b2
  have k (f:Fun) : (avg fun p=>f p/radius T p^4)=L (W T 4*f) :=
    congrArg avg (funext fun p=>(one_div_mul_eq_div _ _).symm)
  rw [show N=(1/100*L (W T 4*X)/L (W T 3))^2+(1/100*L (W T 4*Y)/L (W T 3))^2+(L (W T 4)/L (W T 3))^2 by
    simp only [←k,eX,eY]; rfl]
  have := hc.1
  have := hh.1
  have : r≤1/2 := by dsimp [r,ε]; nlinarith [hc.2,hh.2]
  have : 0<z := by dsimp [z]; linarith
  have : 0≤v := by dsimp [v]; linarith
  have : 0≤1-4*ε := by norm_num [ε]
  have : 0<L (W T 3) := ‹0<z›.trans_le z1
  have : 0<w := this.trans_le z2
  have : 0≤L (W T 4) := ‹0≤v›.trans v1
  have := this.trans v2
  have : 0≤L (W T 4*X) := le_trans (by positivity) a1
  have : 0≤L (W T 4*Y) := le_trans (by positivity) b1
  constructor <;> gcongr

theorem yRatio (x y:ℝ) : liftPoint x y 1/liftPoint x y 2=y :=
  (div_div_div_cancel_right₀ (by positivity) _ _).trans (div_one _)
theorem onSphere (x y:ℝ) : normSq (liftPoint x y)=1 ∧ 0<liftPoint x y 2 := by
  refine ⟨?_,div_pos one_pos (by positivity)⟩
  simp [normSq,liftPoint,div_pow,Real.sq_sqrt (show 0≤1+x^2+y^2 by positivity)]; field_simp; ring

theorem nested : region inner ⊂ region outer := by
  refine ⟨fun z ⟨u,v,hu,hv,hs,e⟩=>⟨u,v/5,hu,by positivity,by linarith,e.trans ?_⟩,fun H=>?_⟩
  · dsimp only [OMA.S_mo_429458.inner,outer]; ring_nf
  · obtain ⟨u,v,hu,hv,hs,e⟩ := H ⟨0,1,le_rfl,zero_le_one,by norm_num,rfl⟩
    have := congrArg (fun w:Fin 3→ℝ=>w 1/w 2) e
    simp only [OMA.S_mo_429458.inner,outer,yRatio] at this
    linarith

end SphericalCounterexample

open SphericalCounterexample in
theorem OMA.solution : type_of% @OMA.S_mo_429458.main := by
  refine ⟨nested,fun _ ⟨_,_,_,_,_,e⟩=>e ▸ onSphere _ _,?_⟩
  exact (meanBounds (1/10) (1/50) (by norm_num) (by norm_num)).2.trans_lt
    (.trans_le (by norm_num [ε]) (meanBounds (1/2) (1/10) (by norm_num) (by norm_num)).1)
