import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1
import Mathlib

/- Continuations of the original 367, 607, 733 prefix. Part 2. -/
open private No37Window367.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1

namespace Via733Part2

private abbrev State := ℕ × ℕ × List ℕ × ℕ × ℕ
private abbrev Covers (s : State) : Prop := No37Window367.Covers s

-- For these paths the 3-adic valuation of r+1 is at most 2.
private def advance (s : State) (r : ℕ) : State :=
  (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t => (r+1) % t != 0),
    r, s.2.2.2.2 + (if (r+1) % 9 = 0 then 2 else if (r+1) % 3 = 0 then 1 else 0))

private def walk (path : List ℕ) : State :=
  path.foldl advance (1629967282045937132765184, 1017749210818606963712269, [1213, 751, 733, 127, 61, 43], 1213, 4)

private theorem empty : ∀ s ∈ ([] : List State), Covers s := by
  intro s h
  exact (List.not_mem_nil h).elim

private theorem add {s : State} {xs : List State} (h : Covers s)
    (hs : ∀ t ∈ xs, Covers t) : ∀ t ∈ s :: xs, Covers t := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact h
  · exact hs t ht

private def via1048573x0 (tail : List ℕ) := 8191 :: 31231 :: 131071 :: 524287 :: 1048447 :: 1048573 :: tail
private def via2096893x1 (tail : List ℕ) := 8191 :: 31231 :: 131071 :: 524287 :: 1048447 :: 2096893 :: tail
private def via524287x2 (tail : List ℕ) := 8191 :: 33023 :: 131071 :: 499711 :: 524287 :: tail
private def via524287x3 (tail : List ℕ) := 8191 :: 31231 :: 131071 :: 524287 :: tail
private def via524287x4 (tail : List ℕ) := 8191 :: 33023 :: 131071 :: 524287 :: tail
private def via131071x5 (tail : List ℕ) := 8191 :: 31231 :: 131071 :: tail
private def via131071x6 (tail : List ℕ) := 8191 :: 33023 :: 131071 :: tail
private def via31231x7 (tail : List ℕ) := 8191 :: 31231 :: tail
private def via33023x8 (tail : List ℕ) := 8191 :: 33023 :: tail

private theorem check (path : List ℕ) {xs : List State} (below : ∀ t ∈ xs, Covers t) :
    type_of% (@No37Window367.of_check (walk path) xs below) :=
  @No37Window367.of_check (walk path) xs below

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b13 : Covers (walk (via524287x4 [])) := by
  have b0 := check (via524287x4 [744727, 1048447, 1048573]) empty (by decide +kernel)
  have b1 := check (via524287x4 [744727, 1048447, 2096893, 2113471, 4194271, 6152191]) empty (by decide +kernel)
  have b2 := check (via524287x4 [744727]) (add b0 (add b1 empty)) (by decide +kernel)
  have b3 := check (via524287x4 [780287]) empty (by decide +kernel)
  have b4 := check (via524287x4 [562943, 1048447, 2096893]) empty (by decide +kernel)
  have b5 := check (via524287x4 [562943, 1048447, 2113471, 4194271]) empty (by decide +kernel)
  have b6 := check (via524287x4 [562943, 1048447]) (add b4 (add b5 empty)) (by decide +kernel)
  have b7 := check (via524287x4 [562943, 1048573, 2113471, 2251771]) empty (by decide +kernel)
  have b8 := check (via524287x4 [562943]) (add b6 (add b7 empty)) (by decide +kernel)
  have b9 := check (via524287x4 [786431, 1048447, 1048573, 2113471, 6152191, 67631071, 196870111]) empty (by decide +kernel)
  have b10 := check (via524287x4 [786431, 1048447, 1048573, 2113471, 6152191]) (add b9 empty) (by decide +kernel)
  have b11 := check (via524287x4 [786431, 1048447, 1048573]) (add b10 empty) (by decide +kernel)
  have b12 := check (via524287x4 [786431]) (add b11 empty) (by decide +kernel)
  exact check (via524287x4 []) (add b2 (add b3 (add b8 (add b12 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b45 : Covers (walk (via131071x6 [])) := by
  have b14 := check (via131071x6 [262111, 524221]) empty (by decide +kernel)
  have b15 := check (via131071x6 [262111, 786431]) empty (by decide +kernel)
  have b16 := check (via131071x6 [262111, 524287, 67108351]) empty (by decide +kernel)
  have b17 := check (via131071x6 [262111]) (add b14 (add b15 (add b16 empty))) (by decide +kernel)
  have b18 := check (via131071x6 [195071]) empty (by decide +kernel)
  have b19 := check (via131071x6 [744727]) empty (by decide +kernel)
  have b20 := check (via131071x6 [786431]) empty (by decide +kernel)
  have b21 := check (via131071x6 [562943]) empty (by decide +kernel)
  have b22 := check (via131071x6 [780287]) empty (by decide +kernel)
  have b23 := check (via131071x6 [743711]) empty (by decide +kernel)
  have b24 := check (via524287x2 [1048573, 2113471, 4194271, 6152191]) empty (by decide +kernel)
  have b25 := check (via524287x2 [1048573, 2113471, 4194271]) (add b24 empty) (by decide +kernel)
  have b26 := check (via524287x2 [1048573]) (add b25 empty) (by decide +kernel)
  have b27 := check (via524287x2 [786431]) empty (by decide +kernel)
  have b28 := check (via524287x2 [1048447, 2113471, 4194271, 16777183]) empty (by decide +kernel)
  have b29 := check (via524287x2 [1048447, 2113471, 4194271]) (add b28 empty) (by decide +kernel)
  have b30 := check (via524287x2 [1048447, 2113471]) (add b29 empty) (by decide +kernel)
  have b31 := check (via524287x2 [1048447]) (add b30 empty) (by decide +kernel)
  have b32 := check (via524287x2 [744727, 2113471]) empty (by decide +kernel)
  have b33 := check (via524287x2 []) (add b26 (add b27 (add b31 (add b32 empty)))) (by decide +kernel)
  have b34 := check (via131071x6 [499711]) (add b33 empty) (by decide +kernel)
  have b35 := check (via131071x6 [308101, 1048447]) empty (by decide +kernel)
  have b36 := check (via131071x6 [308101, 524287, 2113471]) empty (by decide +kernel)
  have b37 := check (via131071x6 [308101, 524287, 4194271, 6152191]) empty (by decide +kernel)
  have b38 := check (via131071x6 [308101, 524287]) (add b36 (add b37 empty)) (by decide +kernel)
  have b39 := check (via131071x6 [308101]) (add b35 (add b38 empty)) (by decide +kernel)
  have b40 := check (via131071x6 [357703]) empty (by decide +kernel)
  have b41 := check (via131071x6 [196583]) empty (by decide +kernel)
  have b42 := check (via131071x6 [374783]) empty (by decide +kernel)
  have b43 := check (via131071x6 [288383]) empty (by decide +kernel)
  have b44 := check (via131071x6 [190753]) empty (by decide +kernel)
  exact check (via131071x6 []) (add b13 (add b17 (add b18 (add b19 (add b20 (add b21 (add b22 (add b23 (add b34 (add b39 (add b40 (add b41 (add b42 (add b43 (add b44 empty))))))))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b82 : Covers (walk (via524287x3 [])) := by
  have b60 := check (via524287x3 [562943, 6152191]) empty (by decide +kernel)
  have b61 := check (via524287x3 [562943]) (add b60 empty) (by decide +kernel)
  have b62 := check (via524287x3 [1008607, 1048573]) empty (by decide +kernel)
  have b63 := check (via524287x3 [1008607]) (add b62 empty) (by decide +kernel)
  have b64 := check (via524287x3 [528383]) empty (by decide +kernel)
  have b65 := check (via524287x3 [1048573]) empty (by decide +kernel)
  have b66 := check (via1048573x0 [6291437]) empty (by decide +kernel)
  have b67 := check (via1048573x0 [11184127]) empty (by decide +kernel)
  have b68 := check (via1048573x0 [5334773]) empty (by decide +kernel)
  have b69 := check (via1048573x0 [6290681]) empty (by decide +kernel)
  have b70 := check (via1048573x0 [6152191, 67108351]) empty (by decide +kernel)
  have b71 := check (via1048573x0 [6152191, 49217527]) empty (by decide +kernel)
  have b72 := check (via1048573x0 []) (add b66 (add b67 (add b68 (add b69 (add b70 (add b71 empty)))))) (by decide +kernel)
  have b73 := check (via2096893x1 [4194271, 6152191, 11184127]) empty (by decide +kernel)
  have b74 := check (via2096893x1 [4194271, 6152191]) (add b73 empty) (by decide +kernel)
  have b75 := check (via2096893x1 [4194271, 5334773]) empty (by decide +kernel)
  have b76 := check (via2096893x1 [4194271]) (add b74 (add b75 empty)) (by decide +kernel)
  have b77 := check (via2096893x1 [3145721]) empty (by decide +kernel)
  have b78 := check (via2096893x1 []) (add b76 (add b77 empty)) (by decide +kernel)
  have b79 := check (via524287x3 [1048447]) (add b72 (add b78 empty)) (by decide +kernel)
  have b80 := check (via524287x3 [744727]) empty (by decide +kernel)
  have b81 := check (via524287x3 [699007]) empty (by decide +kernel)
  exact check (via524287x3 []) (add b61 (add b63 (add b64 (add b65 (add b79 (add b80 (add b81 empty))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b106 : Covers (walk (via131071x5 [])) := by
  have b83 := check (via131071x5 [393191]) empty (by decide +kernel)
  have b84 := check (via131071x5 [589751]) empty (by decide +kernel)
  have b85 := check (via131071x5 [262111, 6152191, 67108351, 100650623]) empty (by decide +kernel)
  have b86 := check (via131071x5 [262111, 6152191, 67108351]) (add b85 empty) (by decide +kernel)
  have b87 := check (via131071x5 [262111, 6152191]) (add b86 empty) (by decide +kernel)
  have b88 := check (via131071x5 [262111]) (add b87 empty) (by decide +kernel)
  have b89 := check (via131071x5 [749543]) empty (by decide +kernel)
  have b90 := check (via131071x5 [699007]) empty (by decide +kernel)
  have b91 := check (via131071x5 [780287]) empty (by decide +kernel)
  have b92 := check (via131071x5 [528383]) empty (by decide +kernel)
  have b93 := check (via131071x5 [349343]) empty (by decide +kernel)
  have b94 := check (via131071x5 [294911]) empty (by decide +kernel)
  have b95 := check (via131071x5 [1008607]) empty (by decide +kernel)
  have b96 := check (via131071x5 [1048447]) empty (by decide +kernel)
  have b97 := check (via131071x5 [562943]) empty (by decide +kernel)
  have b98 := check (via131071x5 [417271]) empty (by decide +kernel)
  have b99 := check (via131071x5 [252151]) empty (by decide +kernel)
  have b100 := check (via131071x5 [744727]) empty (by decide +kernel)
  have b101 := check (via131071x5 [374771]) empty (by decide +kernel)
  have b102 := check (via131071x5 [262127]) empty (by decide +kernel)
  have b103 := check (via131071x5 [786431]) empty (by decide +kernel)
  have b104 := check (via131071x5 [308101]) empty (by decide +kernel)
  have b105 := check (via131071x5 [288383]) empty (by decide +kernel)
  exact check (via131071x5 []) (add b82 (add b83 (add b84 (add b88 (add b89 (add b90 (add b91 (add b92 (add b93 (add b94 (add b95 (add b96 (add b97 (add b98 (add b99 (add b100 (add b101 (add b102 (add b103 (add b104 (add b105 empty))))))))))))))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b130 : Covers (walk (via31231x7 [])) := by
  have b107 := check (via31231x7 [262127]) empty (by decide +kernel)
  have b108 := check (via31231x7 [374771]) empty (by decide +kernel)
  have b109 := check (via31231x7 [294911]) empty (by decide +kernel)
  have b110 := check (via31231x7 [417271]) empty (by decide +kernel)
  have b111 := check (via31231x7 [524287]) empty (by decide +kernel)
  have b112 := check (via31231x7 [98297]) empty (by decide +kernel)
  have b113 := check (via31231x7 [528383]) empty (by decide +kernel)
  have b114 := check (via31231x7 [349343]) empty (by decide +kernel)
  have b115 := check (via31231x7 [393191]) empty (by decide +kernel)
  have b116 := check (via31231x7 [262111, 308101]) empty (by decide +kernel)
  have b117 := check (via31231x7 [262111, 524221]) empty (by decide +kernel)
  have b118 := check (via31231x7 [262111, 417271]) empty (by decide +kernel)
  have b119 := check (via31231x7 [262111]) (add b116 (add b117 (add b118 empty))) (by decide +kernel)
  have b120 := check (via31231x7 [116447, 524287]) empty (by decide +kernel)
  have b121 := check (via31231x7 [116447]) (add b120 empty) (by decide +kernel)
  have b122 := check (via31231x7 [252151]) empty (by decide +kernel)
  have b123 := check (via31231x7 [196583]) empty (by decide +kernel)
  have b124 := check (via31231x7 [190753]) empty (by decide +kernel)
  have b125 := check (via31231x7 [288383]) empty (by decide +kernel)
  have b126 := check (via31231x7 [195071]) empty (by decide +kernel)
  have b127 := check (via31231x7 [131063]) empty (by decide +kernel)
  have b128 := check (via31231x7 [308101]) empty (by decide +kernel)
  have b129 := check (via31231x7 [193757]) empty (by decide +kernel)
  exact check (via31231x7 []) (add b106 (add b107 (add b108 (add b109 (add b110 (add b111 (add b112 (add b113 (add b114 (add b115 (add b119 (add b121 (add b122 (add b123 (add b124 (add b125 (add b126 (add b127 (add b128 (add b129 empty)))))))))))))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b146 : Covers (walk [8191]) := by
  have b46 := check (via33023x8 [524287]) empty (by decide +kernel)
  have b47 := check (via33023x8 [374783]) empty (by decide +kernel)
  have b48 := check (via33023x8 [262111, 308101]) empty (by decide +kernel)
  have b49 := check (via33023x8 [262111]) (add b48 empty) (by decide +kernel)
  have b50 := check (via33023x8 [116447]) empty (by decide +kernel)
  have b51 := check (via33023x8 [91621]) empty (by decide +kernel)
  have b52 := check (via33023x8 [190753]) empty (by decide +kernel)
  have b53 := check (via33023x8 [195071]) empty (by decide +kernel)
  have b54 := check (via33023x8 [196583]) empty (by decide +kernel)
  have b55 := check (via33023x8 [288383]) empty (by decide +kernel)
  have b56 := check (via33023x8 [308101]) empty (by decide +kernel)
  have b57 := check (via33023x8 [499711]) empty (by decide +kernel)
  have b58 := check (via33023x8 [357703]) empty (by decide +kernel)
  have b59 := check (via33023x8 []) (add b45 (add b46 (add b47 (add b49 (add b50 (add b51 (add b52 (add b53 (add b54 (add b55 (add b56 (add b57 (add b58 empty))))))))))))) (by decide +kernel)
  have b131 := check [8191, 98297] empty (by decide +kernel)
  have b132 := check [8191, 48767, 116447, 131071, 262111] empty (by decide +kernel)
  have b133 := check [8191, 48767, 116447] (add b132 empty) (by decide +kernel)
  have b134 := check [8191, 48767, 91621] empty (by decide +kernel)
  have b135 := check [8191, 48767] (add b133 (add b134 empty)) (by decide +kernel)
  have b136 := check [8191, 66047] empty (by decide +kernel)
  have b137 := check [8191, 26387] empty (by decide +kernel)
  have b138 := check [8191, 24767] empty (by decide +kernel)
  have b139 := check [8191, 73727] empty (by decide +kernel)
  have b140 := check [8191, 91621] empty (by decide +kernel)
  have b141 := check [8191, 116447] empty (by decide +kernel)
  have b142 := check [8191, 131071] empty (by decide +kernel)
  have b143 := check [8191, 70271] empty (by decide +kernel)
  have b144 := check [8191, 131063] empty (by decide +kernel)
  have b145 := check [8191, 94427] empty (by decide +kernel)
  exact check [8191] (add b59 (add b130 (add b131 (add b135 (add b136 (add b137 (add b138 (add b139 (add b140 (add b141 (add b142 (add b143 (add b144 (add b145 empty)))))))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
  have b147 := check [6143] empty (by decide +kernel)
  have b148 := check [9011] empty (by decide +kernel)
  have b149 := check [15493] empty (by decide +kernel)
  have b150 := check [20983] empty (by decide +kernel)
  have b151 := check [24767] empty (by decide +kernel)
  have b152 := check [18287] empty (by decide +kernel)
  have b153 := check [26387] empty (by decide +kernel)
  have b154 := check [8783] empty (by decide +kernel)
  have b155 := check [15737] empty (by decide +kernel)
  have b156 := check [] (add b146 (add b147 (add b148 (add b149 (add b150 (add b151 (add b152 (add b153 (add b154 (add b155 empty)))))))))) (by decide +kernel)
  exact b156

end Via733Part2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := Via733Part2.solved
