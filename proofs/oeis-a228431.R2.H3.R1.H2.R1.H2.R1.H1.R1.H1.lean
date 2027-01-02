import OMAReductions.R_oeis_a228431_R2_H3_R1_H2_R1_H2_R1_H1_R1

-- Step oeis-a228431.R2.H3.R1.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a228431.R2.H3.R1.H2.R1.H2.R1.H1.R1
-- Credit: @huurou
-- Adapted from the packed witness table in the 9200 < n ≤ 18400 proof.
-- H1 := ∀ n : ℕ, 4600 < n → n ≤ 6900 → n % 3 = 2 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (x * (x + 1) / 2 + y * (2 * y - 1)).Prime

/-!
Byte table of positive y for n = 4601 + 3i, 0 ≤ i < 767.
The prime wheel and the one-byte record are the method of @huurou, from the
method of @jdehorty in the smaller interval.
-/

private def wheel : ℕ := 0x8003d863253a330e2e34ddbe62e18ae630be4f45199c822fd200b70cd9f5f05590fa45f16f648fa8ab655478993ad76cb65984a735d0244ecefe90f93e9fc55b0b78fd91678c92dc63d5a81661937c1e6c61888dc2429f2372c89f16775e26c30345a4024f284ed8f6db0141fe4eafe07f5d8f48acf74199ed220ea5111970ce47d508a8c3798b7548042b4f25a5e2a2dcbfabb055a64c6753f709233479f14b79799304c6c3b588eedbf93a8dbcea96d40ef5228e978013be37cdd2fb2f69a9038b8faaec1e12be12eecb3209c388924bebf98636452a0ad0cfe8ea81598423ccc4691db2fd6326475b3ba6b61c8bda1831bb6ba8c7afcd394c88fa6dee1edcdd1315ca36b351b8811923c2d0a2bbab0deb83405456fdd5c36c093b62c75a6be4638d85dc550b6e94a673d829f9c92ad57f1aa14fa171716f2661336f9754a8b5003bdd5e652ffa30a023805d896f0ed7dfaadebeef8f10423421b762fd598bb269056a062791f490794a59272ae3c40719188b06b3702ec9c8f6b24016bd64fda37743c065592fcc4137e54516c555426247c8afa1d0e4a9213e808105d74759fc22bc08398abfd934f54b4369b325605c1df506dcee2a1455033d190165860acc9b2726023778f64eb27f1269004de5ae3056f3f18b0d36c68a8605fb25c4d9802cc3932e49a0c2876d37a043164a4c9bbbbeee515e4de8520adeac433257df60bed9ff04611397c6f59022f63d189fcf6165ad8e6cbab0307725280615256da2e30ef84827427b51bcba5bf4554028b95cbec3303aae9c9283141f8bc439c349efe47e1c7e999218c12b32d919ac0e7901f56f6c3c5809323da88436f42a2d65c76bba0b255424879768c2cd5048a0e49a296fb012a5ee499ef53f68e7889ec343c7cda3f06380690dce6616bcd71c53a224f050e69291f6c14301e644de04169668c062a6c1689047d7391970a63fbfee4bcbb0743248d4050dc3ee85d5a8bc11b9157e255fae4b9ad473b4089ecfb5c1e6c8187f4d8d0dfb32eabacbe7e226910134ff76c04f2d6272a2fde3d0a6b751458e0f79bcce3e4b8c8231261fa6aa0f07c84728ae8a4639ab3291083a4c64d0f05cf721b82cb0e84e06534773d80b9ac049876a1ba3b6056223a4aeae5fdb3b65d7e6c8b9bcb105bf98632f0e7c1400fd85963f8b167e7159cb906ce31fd311ef5a31084aa7c4e9ac2818473ac9dbe503259f3c5d65535b93f1de2282af283581908164058fafd5b439683627979f5b77ef82b968659e1e544422247e48a54a3c24428247c123b86dae9ca05328a6e86c08f502e47b73217ed6e31e7cc27535c328e97ef7614bc95cdde87bada2b9b757bda3f49d48ee6be254c95d83304f9e20bf3417ed10e675377cdf1002c817189c93028e74cdec6c621ab2e7e08de7be9b3d61f6c750a4492892cda319497c45d6f0dfff6fa6b01acdf71511332e92442b24441584898525740b5c4510e04e104b339c685e969026aba87ae1a4ef4a59c89d24919be56cea64902246e295060c8ab84b87e9cf2c07a2d078396c79b835985d9600827a097c28404c876435c25386bc8ca6127f22800556c91ad661b0eb63914a4c7ebd7f58ef0dc2bf0cdc16b6fd9a428d62e386f0ff5acc06ae2f4dc0230779f9a00f2de52f604dcc0b762f9ce59b694ac8da701a0d36933796e89e830f624290328a4c0774d56ac50454d4315a330ab4e832ea48fe8c98faf7de21c3cd6d74d2433d10f331924ee88c286a3f50e8fc5a5e771a7db3a5259d061d17743bfcc13b83b56324fe7e5d1e7e1dc192ec468d052b5f75c411d823c62b4cbc9dde80b00ec53360f6e4932705d49db1fa05939298b339cd210c596677016ca042a4bb3d3a457c9860b3359c00355814a43e1862524236041898b4469324f220a35572d7a3339c1693592dedd0dcab7e5166c2037b6e142e10eb96dc62e598e27d7e3f094ff0a22e2dec2c8623271a917eaba8988c1eaea4d6bb5b2a056a79db9badb4660a88ae457c5545ae0b596d2d50ff526e2b0e2e6bab08596309230a5e0a753aac7e2d069e1901732ec8551ab46eb5a21be55b266d50b3aa9b77aa5f1a7fbe9d01e19779fe77c635bfb6da5d9d81c2b29e3ef92e7a0d6ee8f826b4a92ff5d97053068fa30b198dcf39a852017b7ea94ac687002ccbb9c94154248822a79136bc0cee613531c6482d7a9cb937926c0d8118b1db6643cc4142350df23ac5be0888e6036b0843b340f8e085908e4a46d1c7d3f2390bf5b4a6f63e0ed31bdbab4856dafe28172439dcf68be56038db9f9f0999663a8ca57fc0e7f9f6b53024a0619982c0a64ddb0d1e97b742501db8169a167e82e2c4a3a63b92e41c1a1f6b662e9355132d779cfd84c82a6d1cd5461aca16274cbe27132ffec61fa6b0063a334340f263e1a76480928068604fb8080493676940a7e388c500225dbb2e98f3f81fa4ab6cbbd981a95f2684836e585ac62e1eeb62aab5615cfe7dd9ccaabc505bb2c90db39df4dfe37f74bd94b170f07f90010237884caf708bb0e32b67502724365f3651ec04d5bc887731f102b29b7e9846ff610c29f713869904cc52b94d49af640a36f7b817d57411ee70d38090bf7c408b1c4f50a7cb54b54e5e926b8d0d3382012124f8ac4e1186cbcb902c18c9a17ef860abcb0aeea947b967c98e66b865e4609135979c47d915e3fbaf73c275e426ec75b6d76a87f215b2a7432200ac27e26d85b461eeaafb1d453e3c683698d161f2bd978964ce452ff4cb6ebaeaa609c6794d2afe4db60689deb07a7e8ae2cd10b416493c04ba0d067e21388eaafae4b61584b37244ddae76f0dec182defc4007507abe48b18ca5ed8f37005817501c3c617e1c99eec2c2115b135e6a3f939de943ebf3357daf72acb9db1bc768561ccdb5e4d55806b41c9b0a6fb9deeef0e3b4a61b690c274df2a6a2af6dfba49d4a89e91aa56aa495f7da7fd1d23d8304a52d898f1a53fef5bfb5e578fcf0ed2ae907bb8186e7aa8033ac8e1d10ca6b824e89af80eb011610141c3b70596348c6dc1b9ad18924bab05c40051f4687ef433ea470dc702d2a204769cc26705209dd3b670468fd5a63f5f26867a1fbb46037a6b75264e472121798a11d2f48f8ed8c96ff8b998b7cf46a76c21c8317858ad70a6af51d40fa2fc37884a35a8e107dc463dec6bbd4f299668c0f44c87dd24673e7662c1d9fd3defdcc2a52a4759b30913f8ab57256f46446e0b08f8c3fe51e9cb08644f392eec9b381ef42ce7ee8e5dbd254e7f69fcc2d2eef1c84e

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8000 in
private theorem wheel_hits : ∀ i : Fin 102, ∀ j : Fin 128,
    Nat.gcd (2+i.val*128+j.val) wheel ≠ 1 := by
  decide +kernel

private theorem certify {p : ℕ}
    (lo : 1 < p) (hi : p < 13057^2) (h : Nat.gcd p wheel = 1) : p.Prime := by
  by_contra ne
  have a := Nat.minFac_sq_le_self (by omega : 0 < p) ne
  have b := Nat.minFac_prime (show p ≠ 1 by omega)
  have c : p.minFac ≤ 13056 := by
    by_contra! big
    have z := Nat.mul_le_mul (show 13057 ≤ p.minFac by omega) (show 13057 ≤ p.minFac by omega)
    rw [sq] at a hi
    omega
  have dlo := b.two_le
  have bad := wheel_hits ⟨(p.minFac-2)/128,by omega⟩ ⟨(p.minFac-2)%128,by omega⟩
  change Nat.gcd (2+(p.minFac-2)/128*128+(p.minFac-2)%128) wheel ≠ 1 at bad
  rw [show 2+(p.minFac-2)/128*128+(p.minFac-2)%128=p.minFac by omega] at bad
  exact bad (Nat.Coprime.of_dvd_left (Nat.minFac_dvd p) h)

private def isMarked (p : ℕ) : Bool :=
  decide (1 < p) && decide (p < 13057^2) && (Nat.gcd p wheel == 1)

private theorem marked_prime {p : ℕ} (h : isMarked p = true) : p.Prime := by
  simp only [isMarked, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact certify h.1.1 h.1.2 h.2

private def pos (i : ℕ) := 4601 + 3 * i

private def claim (n : ℕ) : Prop :=
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (x * (x+1) / 2 + y * (2*y-1)).Prime

private def test (n y : ℕ) : Bool :=
  let x := n-y
  decide (0 < y ∧ y < n) && isMarked (x*(x+1)/2 + y*(2*y-1))

private theorem useMark {n y : ℕ} (h : test n y = true) : claim n := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨n-y,y,by omega,h.1.1,by omega,marked_prime h.2⟩

private def sweep (z i : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => test (pos i) (z%256) && sweep (z/256) (i+1) k

private def span (a b : ℕ) : Prop :=
  ∀ i : ℕ, a ≤ i → i < b → claim (pos i)

private theorem fill (z a k : ℕ) (h : sweep z a k = true) : span a (a+k) := by
  induction k generalizing a z with
  | zero => intro i le lt; omega
  | succ k ih =>
    intro i le lt
    rw [sweep,Bool.and_eq_true] at h
    by_cases e : i = a
    · subst i
      exact useMark h.1
    exact ih (z/256) (a+1) h.2 i (by omega) (by omega)

private theorem link {a b c : ℕ} (l : span a b) (r : span b c) : span a c := by
  intro i le lt
  by_cases u : i < b
  · exact l i le u
  exact r i (by omega) lt

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
private theorem rows0 : span 0 96 := by
  apply fill 0x1352250107670a4c131649250437491c1f1622a92b0a0d281307250128070a25134f220410160104280a012510223110135e0d101f1316282807190d1c162228130a190113070a2507070101132b223d070a014c040a0131048b490110072210 0 96
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
private theorem rows96 : span 96 192 := by
  apply fill 0x4162501372e0d25040a16851f070101402e0df11037010404161928100a310d131f3104074f3a012b0a0104282e010107070d25042b0a0d041f1619130a310404072201041f2501073a5204130701190413017c04070d252b1f8501072b0134 96 96
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
private theorem rows192 : span 192 288 := by
  apply fill 0x28130104130a01044013013107071604342e0a0434162e011f1f5204434f319d1f22252804071910132e013d1f523d01101f1931131325041013013407760a01580a010d044316041c0a0d011c0a22011f4f0d0407130d3d07130a04280a0d34 192 96
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
private theorem rows288 : span 288 384 := by
  apply fill 0x5b1f220d28131901430a2e100416317c1f070110137f522828225e0d40163128041619317f0725191c2e010110070125100a01254f22010d2813253410072e2828130a1004525201070a01017c166110040a01011f160a4c130a0d7c341f1904 288 96
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
private theorem rows384 : span 384 480 := by
  apply fill 0x280722014c370125130a2e014c1325284c16010104221910041622011f0a0a3404220a281f0a22191f130a1013070131671f161c104f01043416521c041f0a1007730104130a2204102b252804225231071622011c072e61100701314c430a01 384 96
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
private theorem rows480 : span 480 576 := by
  apply fill 0x102e012867134601044f0d28071f310113130a0d28070d2540220a100407013104070d01432e2204282e2e284f07164c1f3a251913132501071f013d041f22011316310d07130a0113160110074f3d580713221904221901048e01010722310d 480 96
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
private theorem rows576 : span 576 672 := by
  apply fill 0x2b0a010d04130d04072e310143166131133716011c37010d1f0701044c37521c1f071901130a31252b0a3d0d285e0a2504523d04132216344c13497c045b0a01401f0a012b0a2201341f010d104f22281007011010136a7c1c1f160d4c433d04 576 96
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
private theorem rows672 : span 672 767 := by
  apply fill 0x130a10432201287007310404072e28102b0a04071f0a1907160131041f3d010416160170070a1c43520a282b370104401f7910102e61311f0a2501072e0101070a160113526d0d040a3128130a313d28130101041f0d491f52223d280a2e28 672 95
  decide +kernel

private theorem allRows : span 0 767 := (link (link (link rows0 rows96) (link rows192 rows288)) (link (link rows384 rows480) (link rows576 rows672)))

theorem OMA.solution : OMA.R_oeis_a228431_R2_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n lo hi cls
  have hit := allRows ((n-4601)/3) (Nat.zero_le _) (by omega)
  rw [show pos ((n-4601)/3) = n by unfold pos; omega] at hit
  exact hit
