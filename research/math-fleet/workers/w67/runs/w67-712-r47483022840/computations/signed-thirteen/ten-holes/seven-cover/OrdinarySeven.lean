prelude
import Init.Omega

namespace FleetHelpers.OrdinarySeven

private theorem pairLower {m a b c d e : Int} (h0 : 1≤a) (h1 : 1≤b) (h2 : 1≤c) (h3 : 1≤d) (h4 : 1≤e) (id : a+b+c+d+e=2*m) : 0≤m-3 := by omega

private theorem projectedBound {q l excess : Int} (z : 0≤excess) (id : 2+l-q=excess) : q≤2+l := by omega

private theorem zeroPair {q l r o a b : Int} (posit : 0≤q) (hl : 0≤l) (hr : 0≤r) (ho : 0≤o) (mass : q+l+r+o=3) (sa : q+l=3*a) (sb : q+r=3*b) (projection : q≤2+l) : q=0 := by omega

def total (w : Nat → Int) : Int := (((((w 0 + w 1) + (w 2 + w 3)) + ((w 4 + w 5) + (w 6 + w 7))) + (((w 8 + w 9) + (w 10 + w 11)) + ((w 12 + w 13) + (w 14 + (w 15 + w 16))))) + ((((w 17 + w 18) + (w 19 + w 20)) + ((w 21 + w 22) + (w 23 + (w 24 + w 25)))) + (((w 26 + w 27) + (w 28 + w 29)) + ((w 30 + w 31) + (w 32 + (w 33 + w 34))))))

def pair (w : Nat → Int) : Nat → Int
  | 0 => (((w 0 + w 1) + (w 2 + (w 5 + w 6))) + ((w 9 + w 15) + (w 16 + (w 19 + w 25))))
  | 1 => (((w 0 + w 1) + (w 3 + (w 5 + w 7))) + ((w 10 + w 15) + (w 17 + (w 20 + w 26))))
  | 2 => (((w 0 + w 1) + (w 4 + (w 5 + w 8))) + ((w 11 + w 15) + (w 18 + (w 21 + w 27))))
  | 3 => (((w 0 + w 2) + (w 3 + (w 6 + w 7))) + ((w 12 + w 16) + (w 17 + (w 22 + w 28))))
  | 4 => (((w 0 + w 2) + (w 4 + (w 6 + w 8))) + ((w 13 + w 16) + (w 18 + (w 23 + w 29))))
  | 5 => (((w 0 + w 3) + (w 4 + (w 7 + w 8))) + ((w 14 + w 17) + (w 18 + (w 24 + w 30))))
  | 6 => (((w 1 + w 2) + (w 3 + (w 9 + w 10))) + ((w 12 + w 19) + (w 20 + (w 22 + w 31))))
  | 7 => (((w 1 + w 2) + (w 4 + (w 9 + w 11))) + ((w 13 + w 19) + (w 21 + (w 23 + w 32))))
  | 8 => (((w 1 + w 3) + (w 4 + (w 10 + w 11))) + ((w 14 + w 20) + (w 21 + (w 24 + w 33))))
  | 9 => (((w 2 + w 3) + (w 4 + (w 12 + w 13))) + ((w 14 + w 22) + (w 23 + (w 24 + w 34))))
  | 10 => (((w 5 + w 6) + (w 7 + (w 9 + w 10))) + ((w 12 + w 25) + (w 26 + (w 28 + w 31))))
  | 11 => (((w 5 + w 6) + (w 8 + (w 9 + w 11))) + ((w 13 + w 25) + (w 27 + (w 29 + w 32))))
  | 12 => (((w 5 + w 7) + (w 8 + (w 10 + w 11))) + ((w 14 + w 26) + (w 27 + (w 30 + w 33))))
  | 13 => (((w 6 + w 7) + (w 8 + (w 12 + w 13))) + ((w 14 + w 28) + (w 29 + (w 30 + w 34))))
  | 14 => (((w 9 + w 10) + (w 11 + (w 12 + w 13))) + ((w 14 + w 31) + (w 32 + (w 33 + w 34))))
  | 15 => (((w 15 + w 16) + (w 17 + (w 19 + w 20))) + ((w 22 + w 25) + (w 26 + (w 28 + w 31))))
  | 16 => (((w 15 + w 16) + (w 18 + (w 19 + w 21))) + ((w 23 + w 25) + (w 27 + (w 29 + w 32))))
  | 17 => (((w 15 + w 17) + (w 18 + (w 20 + w 21))) + ((w 24 + w 26) + (w 27 + (w 30 + w 33))))
  | 18 => (((w 16 + w 17) + (w 18 + (w 22 + w 23))) + ((w 24 + w 28) + (w 29 + (w 30 + w 34))))
  | 19 => (((w 19 + w 20) + (w 21 + (w 22 + w 23))) + ((w 24 + w 31) + (w 32 + (w 33 + w 34))))
  | 20 => (((w 25 + w 26) + (w 27 + (w 28 + w 29))) + ((w 30 + w 31) + (w 32 + (w 33 + w 34))))
  | _ => 0

def triple (w : Nat → Int) : Nat → Int
  | 0 => ((w 0 + w 1) + (w 5 + w 15))
  | 1 => ((w 0 + w 2) + (w 6 + w 16))
  | 2 => ((w 0 + w 3) + (w 7 + w 17))
  | 3 => ((w 0 + w 4) + (w 8 + w 18))
  | 4 => ((w 1 + w 2) + (w 9 + w 19))
  | 5 => ((w 1 + w 3) + (w 10 + w 20))
  | 6 => ((w 1 + w 4) + (w 11 + w 21))
  | 7 => ((w 2 + w 3) + (w 12 + w 22))
  | 8 => ((w 2 + w 4) + (w 13 + w 23))
  | 9 => ((w 3 + w 4) + (w 14 + w 24))
  | 10 => ((w 5 + w 6) + (w 9 + w 25))
  | 11 => ((w 5 + w 7) + (w 10 + w 26))
  | 12 => ((w 5 + w 8) + (w 11 + w 27))
  | 13 => ((w 6 + w 7) + (w 12 + w 28))
  | 14 => ((w 6 + w 8) + (w 13 + w 29))
  | 15 => ((w 7 + w 8) + (w 14 + w 30))
  | 16 => ((w 9 + w 10) + (w 12 + w 31))
  | 17 => ((w 9 + w 11) + (w 13 + w 32))
  | 18 => ((w 10 + w 11) + (w 14 + w 33))
  | 19 => ((w 12 + w 13) + (w 14 + w 34))
  | 20 => ((w 15 + w 16) + (w 19 + w 25))
  | 21 => ((w 15 + w 17) + (w 20 + w 26))
  | 22 => ((w 15 + w 18) + (w 21 + w 27))
  | 23 => ((w 16 + w 17) + (w 22 + w 28))
  | 24 => ((w 16 + w 18) + (w 23 + w 29))
  | 25 => ((w 17 + w 18) + (w 24 + w 30))
  | 26 => ((w 19 + w 20) + (w 22 + w 31))
  | 27 => ((w 19 + w 21) + (w 23 + w 32))
  | 28 => ((w 20 + w 21) + (w 24 + w 33))
  | 29 => ((w 22 + w 23) + (w 24 + w 34))
  | 30 => ((w 25 + w 26) + (w 28 + w 31))
  | 31 => ((w 25 + w 27) + (w 29 + w 32))
  | 32 => ((w 26 + w 27) + (w 30 + w 33))
  | 33 => ((w 28 + w 29) + (w 30 + w 34))
  | 34 => ((w 31 + w 32) + (w 33 + w 34))
  | _ => 0

def point (w : Nat → Int) : Nat → Int
  | 0 => ((((w 0 + w 1) + (w 2 + (w 3 + w 5))) + ((w 6 + w 7) + (w 9 + (w 10 + w 12)))) + (((w 15 + w 16) + (w 17 + (w 19 + w 20))) + ((w 22 + w 25) + (w 26 + (w 28 + w 31)))))
  | 1 => ((((w 0 + w 1) + (w 2 + (w 4 + w 5))) + ((w 6 + w 8) + (w 9 + (w 11 + w 13)))) + (((w 15 + w 16) + (w 18 + (w 19 + w 21))) + ((w 23 + w 25) + (w 27 + (w 29 + w 32)))))
  | 2 => ((((w 0 + w 1) + (w 3 + (w 4 + w 5))) + ((w 7 + w 8) + (w 10 + (w 11 + w 14)))) + (((w 15 + w 17) + (w 18 + (w 20 + w 21))) + ((w 24 + w 26) + (w 27 + (w 30 + w 33)))))
  | 3 => ((((w 0 + w 2) + (w 3 + (w 4 + w 6))) + ((w 7 + w 8) + (w 12 + (w 13 + w 14)))) + (((w 16 + w 17) + (w 18 + (w 22 + w 23))) + ((w 24 + w 28) + (w 29 + (w 30 + w 34)))))
  | 4 => ((((w 1 + w 2) + (w 3 + (w 4 + w 9))) + ((w 10 + w 11) + (w 12 + (w 13 + w 14)))) + (((w 19 + w 20) + (w 21 + (w 22 + w 23))) + ((w 24 + w 31) + (w 32 + (w 33 + w 34)))))
  | 5 => ((((w 5 + w 6) + (w 7 + (w 8 + w 9))) + ((w 10 + w 11) + (w 12 + (w 13 + w 14)))) + (((w 25 + w 26) + (w 27 + (w 28 + w 29))) + ((w 30 + w 31) + (w 32 + (w 33 + w 34)))))
  | 6 => ((((w 15 + w 16) + (w 17 + (w 18 + w 19))) + ((w 20 + w 21) + (w 22 + (w 23 + w 24)))) + (((w 25 + w 26) + (w 27 + (w 28 + w 29))) + ((w 30 + w 31) + (w 32 + (w 33 + w 34)))))
  | _ => 0

set_option maxHeartbeats 1500000

theorem elevenCannotCover (w : Nat → Int) (mass : total w = 11) (covers : ∀ j, j < 35 → 1 ≤ triple w j) : False := by
  have h0 := covers 0 (by decide)
  have h1 := covers 1 (by decide)
  have h2 := covers 2 (by decide)
  have h3 := covers 3 (by decide)
  have h4 := covers 4 (by decide)
  have h5 := covers 5 (by decide)
  have h6 := covers 6 (by decide)
  have h7 := covers 7 (by decide)
  have h8 := covers 8 (by decide)
  have h9 := covers 9 (by decide)
  have h10 := covers 10 (by decide)
  have h11 := covers 11 (by decide)
  have h12 := covers 12 (by decide)
  have h13 := covers 13 (by decide)
  have h14 := covers 14 (by decide)
  have h15 := covers 15 (by decide)
  have h16 := covers 16 (by decide)
  have h17 := covers 17 (by decide)
  have h18 := covers 18 (by decide)
  have h19 := covers 19 (by decide)
  have h20 := covers 20 (by decide)
  have h21 := covers 21 (by decide)
  have h22 := covers 22 (by decide)
  have h23 := covers 23 (by decide)
  have h24 := covers 24 (by decide)
  have h25 := covers 25 (by decide)
  have h26 := covers 26 (by decide)
  have h27 := covers 27 (by decide)
  have h28 := covers 28 (by decide)
  have h29 := covers 29 (by decide)
  have h30 := covers 30 (by decide)
  have h31 := covers 31 (by decide)
  have h32 := covers 32 (by decide)
  have h33 := covers 33 (by decide)
  have h34 := covers 34 (by decide)
  have lo0 : 0≤pair w 0-3 := pairLower h0 h1 h4 h10 h20 (by simp only [triple, pair]; omega)
  have lo1 : 0≤pair w 1-3 := pairLower h0 h2 h5 h11 h21 (by simp only [triple, pair]; omega)
  have lo2 : 0≤pair w 2-3 := pairLower h0 h3 h6 h12 h22 (by simp only [triple, pair]; omega)
  have lo3 : 0≤pair w 3-3 := pairLower h1 h2 h7 h13 h23 (by simp only [triple, pair]; omega)
  have lo4 : 0≤pair w 4-3 := pairLower h1 h3 h8 h14 h24 (by simp only [triple, pair]; omega)
  have lo5 : 0≤pair w 5-3 := pairLower h2 h3 h9 h15 h25 (by simp only [triple, pair]; omega)
  have lo6 : 0≤pair w 6-3 := pairLower h4 h5 h7 h16 h26 (by simp only [triple, pair]; omega)
  have lo7 : 0≤pair w 7-3 := pairLower h4 h6 h8 h17 h27 (by simp only [triple, pair]; omega)
  have lo8 : 0≤pair w 8-3 := pairLower h5 h6 h9 h18 h28 (by simp only [triple, pair]; omega)
  have lo9 : 0≤pair w 9-3 := pairLower h7 h8 h9 h19 h29 (by simp only [triple, pair]; omega)
  have lo10 : 0≤pair w 10-3 := pairLower h10 h11 h13 h16 h30 (by simp only [triple, pair]; omega)
  have lo11 : 0≤pair w 11-3 := pairLower h10 h12 h14 h17 h31 (by simp only [triple, pair]; omega)
  have lo12 : 0≤pair w 12-3 := pairLower h11 h12 h15 h18 h32 (by simp only [triple, pair]; omega)
  have lo13 : 0≤pair w 13-3 := pairLower h13 h14 h15 h19 h33 (by simp only [triple, pair]; omega)
  have lo14 : 0≤pair w 14-3 := pairLower h16 h17 h18 h19 h34 (by simp only [triple, pair]; omega)
  have lo15 : 0≤pair w 15-3 := pairLower h20 h21 h23 h26 h30 (by simp only [triple, pair]; omega)
  have lo16 : 0≤pair w 16-3 := pairLower h20 h22 h24 h27 h31 (by simp only [triple, pair]; omega)
  have lo17 : 0≤pair w 17-3 := pairLower h21 h22 h25 h28 h32 (by simp only [triple, pair]; omega)
  have lo18 : 0≤pair w 18-3 := pairLower h23 h24 h25 h29 h33 (by simp only [triple, pair]; omega)
  have lo19 : 0≤pair w 19-3 := pairLower h26 h27 h28 h29 h34 (by simp only [triple, pair]; omega)
  have lo20 : 0≤pair w 20-3 := pairLower h30 h31 h32 h33 h34 (by simp only [triple, pair]; omega)
  have ht0 : 0≤triple w 0-1 := by omega
  have ht1 : 0≤triple w 1-1 := by omega
  have ht2 : 0≤triple w 2-1 := by omega
  have ht3 : 0≤triple w 3-1 := by omega
  have ht4 : 0≤triple w 4-1 := by omega
  have ht5 : 0≤triple w 5-1 := by omega
  have ht6 : 0≤triple w 6-1 := by omega
  have ht7 : 0≤triple w 7-1 := by omega
  have ht8 : 0≤triple w 8-1 := by omega
  have ht9 : 0≤triple w 9-1 := by omega
  have ht10 : 0≤triple w 10-1 := by omega
  have ht11 : 0≤triple w 11-1 := by omega
  have ht12 : 0≤triple w 12-1 := by omega
  have ht13 : 0≤triple w 13-1 := by omega
  have ht14 : 0≤triple w 14-1 := by omega
  have ht15 : 0≤triple w 15-1 := by omega
  have ht16 : 0≤triple w 16-1 := by omega
  have ht17 : 0≤triple w 17-1 := by omega
  have ht18 : 0≤triple w 18-1 := by omega
  have ht19 : 0≤triple w 19-1 := by omega
  have ht20 : 0≤triple w 20-1 := by omega
  have ht21 : 0≤triple w 21-1 := by omega
  have ht22 : 0≤triple w 22-1 := by omega
  have ht23 : 0≤triple w 23-1 := by omega
  have ht24 : 0≤triple w 24-1 := by omega
  have ht25 : 0≤triple w 25-1 := by omega
  have ht26 : 0≤triple w 26-1 := by omega
  have ht27 : 0≤triple w 27-1 := by omega
  have ht28 : 0≤triple w 28-1 := by omega
  have ht29 : 0≤triple w 29-1 := by omega
  have ht30 : 0≤triple w 30-1 := by omega
  have ht31 : 0≤triple w 31-1 := by omega
  have ht32 : 0≤triple w 32-1 := by omega
  have ht33 : 0≤triple w 33-1 := by omega
  have ht34 : 0≤triple w 34-1 := by omega
  have zero0 : pair w 0-3=0 :=
    zeroPair (a := point w 0-6) (b := point w 1-6) lo0
      (Int.add_nonneg (Int.add_nonneg lo1 lo3) (Int.add_nonneg lo6 (Int.add_nonneg lo10 lo15)))
      (Int.add_nonneg (Int.add_nonneg lo2 lo4) (Int.add_nonneg lo7 (Int.add_nonneg lo11 lo16)))
      (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg lo5 lo8) (Int.add_nonneg lo9 (Int.add_nonneg lo12 lo13))) (Int.add_nonneg (Int.add_nonneg lo14 lo17) (Int.add_nonneg lo18 (Int.add_nonneg lo19 lo20))))
      (by simp only [pair]; simp only [total] at mass; omega)
      (by simp only [pair, point]; omega) (by simp only [pair, point]; omega)
      (projectedBound (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg ht2 ht5) (Int.add_nonneg ht7 (Int.add_nonneg ht11 ht13))) (Int.add_nonneg (Int.add_nonneg ht16 ht21) (Int.add_nonneg ht23 (Int.add_nonneg ht26 ht30)))) (by simp only [pair, triple]; omega))
  have zero1 : pair w 1-3=0 :=
    zeroPair (a := point w 0-6) (b := point w 2-6) lo1
      (Int.add_nonneg (Int.add_nonneg lo0 lo3) (Int.add_nonneg lo6 (Int.add_nonneg lo10 lo15)))
      (Int.add_nonneg (Int.add_nonneg lo2 lo5) (Int.add_nonneg lo8 (Int.add_nonneg lo12 lo17)))
      (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg lo4 lo7) (Int.add_nonneg lo9 (Int.add_nonneg lo11 lo13))) (Int.add_nonneg (Int.add_nonneg lo14 lo16) (Int.add_nonneg lo18 (Int.add_nonneg lo19 lo20))))
      (by simp only [pair]; simp only [total] at mass; omega)
      (by simp only [pair, point]; omega) (by simp only [pair, point]; omega)
      (projectedBound (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg ht1 ht4) (Int.add_nonneg ht7 (Int.add_nonneg ht10 ht13))) (Int.add_nonneg (Int.add_nonneg ht16 ht20) (Int.add_nonneg ht23 (Int.add_nonneg ht26 ht30)))) (by simp only [pair, triple]; omega))
  have zero2 : pair w 2-3=0 :=
    zeroPair (a := point w 1-6) (b := point w 2-6) lo2
      (Int.add_nonneg (Int.add_nonneg lo0 lo4) (Int.add_nonneg lo7 (Int.add_nonneg lo11 lo16)))
      (Int.add_nonneg (Int.add_nonneg lo1 lo5) (Int.add_nonneg lo8 (Int.add_nonneg lo12 lo17)))
      (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg lo3 lo6) (Int.add_nonneg lo9 (Int.add_nonneg lo10 lo13))) (Int.add_nonneg (Int.add_nonneg lo14 lo15) (Int.add_nonneg lo18 (Int.add_nonneg lo19 lo20))))
      (by simp only [pair]; simp only [total] at mass; omega)
      (by simp only [pair, point]; omega) (by simp only [pair, point]; omega)
      (projectedBound (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg ht1 ht4) (Int.add_nonneg ht8 (Int.add_nonneg ht10 ht14))) (Int.add_nonneg (Int.add_nonneg ht17 ht20) (Int.add_nonneg ht24 (Int.add_nonneg ht27 ht31)))) (by simp only [pair, triple]; omega))
  have zero3 : pair w 3-3=0 :=
    zeroPair (a := point w 0-6) (b := point w 3-6) lo3
      (Int.add_nonneg (Int.add_nonneg lo0 lo1) (Int.add_nonneg lo6 (Int.add_nonneg lo10 lo15)))
      (Int.add_nonneg (Int.add_nonneg lo4 lo5) (Int.add_nonneg lo9 (Int.add_nonneg lo13 lo18)))
      (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg lo2 lo7) (Int.add_nonneg lo8 (Int.add_nonneg lo11 lo12))) (Int.add_nonneg (Int.add_nonneg lo14 lo16) (Int.add_nonneg lo17 (Int.add_nonneg lo19 lo20))))
      (by simp only [pair]; simp only [total] at mass; omega)
      (by simp only [pair, point]; omega) (by simp only [pair, point]; omega)
      (projectedBound (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg ht0 ht4) (Int.add_nonneg ht5 (Int.add_nonneg ht10 ht11))) (Int.add_nonneg (Int.add_nonneg ht16 ht20) (Int.add_nonneg ht21 (Int.add_nonneg ht26 ht30)))) (by simp only [pair, triple]; omega))
  have zero4 : pair w 4-3=0 :=
    zeroPair (a := point w 1-6) (b := point w 3-6) lo4
      (Int.add_nonneg (Int.add_nonneg lo0 lo2) (Int.add_nonneg lo7 (Int.add_nonneg lo11 lo16)))
      (Int.add_nonneg (Int.add_nonneg lo3 lo5) (Int.add_nonneg lo9 (Int.add_nonneg lo13 lo18)))
      (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg lo1 lo6) (Int.add_nonneg lo8 (Int.add_nonneg lo10 lo12))) (Int.add_nonneg (Int.add_nonneg lo14 lo15) (Int.add_nonneg lo17 (Int.add_nonneg lo19 lo20))))
      (by simp only [pair]; simp only [total] at mass; omega)
      (by simp only [pair, point]; omega) (by simp only [pair, point]; omega)
      (projectedBound (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg ht0 ht4) (Int.add_nonneg ht6 (Int.add_nonneg ht10 ht12))) (Int.add_nonneg (Int.add_nonneg ht17 ht20) (Int.add_nonneg ht22 (Int.add_nonneg ht27 ht31)))) (by simp only [pair, triple]; omega))
  have zero5 : pair w 5-3=0 :=
    zeroPair (a := point w 2-6) (b := point w 3-6) lo5
      (Int.add_nonneg (Int.add_nonneg lo1 lo2) (Int.add_nonneg lo8 (Int.add_nonneg lo12 lo17)))
      (Int.add_nonneg (Int.add_nonneg lo3 lo4) (Int.add_nonneg lo9 (Int.add_nonneg lo13 lo18)))
      (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg lo0 lo6) (Int.add_nonneg lo7 (Int.add_nonneg lo10 lo11))) (Int.add_nonneg (Int.add_nonneg lo14 lo15) (Int.add_nonneg lo16 (Int.add_nonneg lo19 lo20))))
      (by simp only [pair]; simp only [total] at mass; omega)
      (by simp only [pair, point]; omega) (by simp only [pair, point]; omega)
      (projectedBound (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg ht0 ht5) (Int.add_nonneg ht6 (Int.add_nonneg ht11 ht12))) (Int.add_nonneg (Int.add_nonneg ht18 ht21) (Int.add_nonneg ht22 (Int.add_nonneg ht28 ht32)))) (by simp only [pair, triple]; omega))
  have zero6 : pair w 6-3=0 :=
    zeroPair (a := point w 0-6) (b := point w 4-6) lo6
      (Int.add_nonneg (Int.add_nonneg lo0 lo1) (Int.add_nonneg lo3 (Int.add_nonneg lo10 lo15)))
      (Int.add_nonneg (Int.add_nonneg lo7 lo8) (Int.add_nonneg lo9 (Int.add_nonneg lo14 lo19)))
      (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg lo2 lo4) (Int.add_nonneg lo5 (Int.add_nonneg lo11 lo12))) (Int.add_nonneg (Int.add_nonneg lo13 lo16) (Int.add_nonneg lo17 (Int.add_nonneg lo18 lo20))))
      (by simp only [pair]; simp only [total] at mass; omega)
      (by simp only [pair, point]; omega) (by simp only [pair, point]; omega)
      (projectedBound (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg ht0 ht1) (Int.add_nonneg ht2 (Int.add_nonneg ht10 ht11))) (Int.add_nonneg (Int.add_nonneg ht13 ht20) (Int.add_nonneg ht21 (Int.add_nonneg ht23 ht30)))) (by simp only [pair, triple]; omega))
  have zero7 : pair w 7-3=0 :=
    zeroPair (a := point w 1-6) (b := point w 4-6) lo7
      (Int.add_nonneg (Int.add_nonneg lo0 lo2) (Int.add_nonneg lo4 (Int.add_nonneg lo11 lo16)))
      (Int.add_nonneg (Int.add_nonneg lo6 lo8) (Int.add_nonneg lo9 (Int.add_nonneg lo14 lo19)))
      (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg lo1 lo3) (Int.add_nonneg lo5 (Int.add_nonneg lo10 lo12))) (Int.add_nonneg (Int.add_nonneg lo13 lo15) (Int.add_nonneg lo17 (Int.add_nonneg lo18 lo20))))
      (by simp only [pair]; simp only [total] at mass; omega)
      (by simp only [pair, point]; omega) (by simp only [pair, point]; omega)
      (projectedBound (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg ht0 ht1) (Int.add_nonneg ht3 (Int.add_nonneg ht10 ht12))) (Int.add_nonneg (Int.add_nonneg ht14 ht20) (Int.add_nonneg ht22 (Int.add_nonneg ht24 ht31)))) (by simp only [pair, triple]; omega))
  have zero8 : pair w 8-3=0 :=
    zeroPair (a := point w 2-6) (b := point w 4-6) lo8
      (Int.add_nonneg (Int.add_nonneg lo1 lo2) (Int.add_nonneg lo5 (Int.add_nonneg lo12 lo17)))
      (Int.add_nonneg (Int.add_nonneg lo6 lo7) (Int.add_nonneg lo9 (Int.add_nonneg lo14 lo19)))
      (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg lo0 lo3) (Int.add_nonneg lo4 (Int.add_nonneg lo10 lo11))) (Int.add_nonneg (Int.add_nonneg lo13 lo15) (Int.add_nonneg lo16 (Int.add_nonneg lo18 lo20))))
      (by simp only [pair]; simp only [total] at mass; omega)
      (by simp only [pair, point]; omega) (by simp only [pair, point]; omega)
      (projectedBound (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg ht0 ht2) (Int.add_nonneg ht3 (Int.add_nonneg ht11 ht12))) (Int.add_nonneg (Int.add_nonneg ht15 ht21) (Int.add_nonneg ht22 (Int.add_nonneg ht25 ht32)))) (by simp only [pair, triple]; omega))
  have zero9 : pair w 9-3=0 :=
    zeroPair (a := point w 3-6) (b := point w 4-6) lo9
      (Int.add_nonneg (Int.add_nonneg lo3 lo4) (Int.add_nonneg lo5 (Int.add_nonneg lo13 lo18)))
      (Int.add_nonneg (Int.add_nonneg lo6 lo7) (Int.add_nonneg lo8 (Int.add_nonneg lo14 lo19)))
      (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg lo0 lo1) (Int.add_nonneg lo2 (Int.add_nonneg lo10 lo11))) (Int.add_nonneg (Int.add_nonneg lo12 lo15) (Int.add_nonneg lo16 (Int.add_nonneg lo17 lo20))))
      (by simp only [pair]; simp only [total] at mass; omega)
      (by simp only [pair, point]; omega) (by simp only [pair, point]; omega)
      (projectedBound (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg ht1 ht2) (Int.add_nonneg ht3 (Int.add_nonneg ht13 ht14))) (Int.add_nonneg (Int.add_nonneg ht15 ht23) (Int.add_nonneg ht24 (Int.add_nonneg ht25 ht33)))) (by simp only [pair, triple]; omega))
  have zero10 : pair w 10-3=0 :=
    zeroPair (a := point w 0-6) (b := point w 5-6) lo10
      (Int.add_nonneg (Int.add_nonneg lo0 lo1) (Int.add_nonneg lo3 (Int.add_nonneg lo6 lo15)))
      (Int.add_nonneg (Int.add_nonneg lo11 lo12) (Int.add_nonneg lo13 (Int.add_nonneg lo14 lo20)))
      (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg lo2 lo4) (Int.add_nonneg lo5 (Int.add_nonneg lo7 lo8))) (Int.add_nonneg (Int.add_nonneg lo9 lo16) (Int.add_nonneg lo17 (Int.add_nonneg lo18 lo19))))
      (by simp only [pair]; simp only [total] at mass; omega)
      (by simp only [pair, point]; omega) (by simp only [pair, point]; omega)
      (projectedBound (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg ht0 ht1) (Int.add_nonneg ht2 (Int.add_nonneg ht4 ht5))) (Int.add_nonneg (Int.add_nonneg ht7 ht20) (Int.add_nonneg ht21 (Int.add_nonneg ht23 ht26)))) (by simp only [pair, triple]; omega))
  have zero11 : pair w 11-3=0 :=
    zeroPair (a := point w 1-6) (b := point w 5-6) lo11
      (Int.add_nonneg (Int.add_nonneg lo0 lo2) (Int.add_nonneg lo4 (Int.add_nonneg lo7 lo16)))
      (Int.add_nonneg (Int.add_nonneg lo10 lo12) (Int.add_nonneg lo13 (Int.add_nonneg lo14 lo20)))
      (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg lo1 lo3) (Int.add_nonneg lo5 (Int.add_nonneg lo6 lo8))) (Int.add_nonneg (Int.add_nonneg lo9 lo15) (Int.add_nonneg lo17 (Int.add_nonneg lo18 lo19))))
      (by simp only [pair]; simp only [total] at mass; omega)
      (by simp only [pair, point]; omega) (by simp only [pair, point]; omega)
      (projectedBound (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg ht0 ht1) (Int.add_nonneg ht3 (Int.add_nonneg ht4 ht6))) (Int.add_nonneg (Int.add_nonneg ht8 ht20) (Int.add_nonneg ht22 (Int.add_nonneg ht24 ht27)))) (by simp only [pair, triple]; omega))
  have zero12 : pair w 12-3=0 :=
    zeroPair (a := point w 2-6) (b := point w 5-6) lo12
      (Int.add_nonneg (Int.add_nonneg lo1 lo2) (Int.add_nonneg lo5 (Int.add_nonneg lo8 lo17)))
      (Int.add_nonneg (Int.add_nonneg lo10 lo11) (Int.add_nonneg lo13 (Int.add_nonneg lo14 lo20)))
      (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg lo0 lo3) (Int.add_nonneg lo4 (Int.add_nonneg lo6 lo7))) (Int.add_nonneg (Int.add_nonneg lo9 lo15) (Int.add_nonneg lo16 (Int.add_nonneg lo18 lo19))))
      (by simp only [pair]; simp only [total] at mass; omega)
      (by simp only [pair, point]; omega) (by simp only [pair, point]; omega)
      (projectedBound (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg ht0 ht2) (Int.add_nonneg ht3 (Int.add_nonneg ht5 ht6))) (Int.add_nonneg (Int.add_nonneg ht9 ht21) (Int.add_nonneg ht22 (Int.add_nonneg ht25 ht28)))) (by simp only [pair, triple]; omega))
  have zero13 : pair w 13-3=0 :=
    zeroPair (a := point w 3-6) (b := point w 5-6) lo13
      (Int.add_nonneg (Int.add_nonneg lo3 lo4) (Int.add_nonneg lo5 (Int.add_nonneg lo9 lo18)))
      (Int.add_nonneg (Int.add_nonneg lo10 lo11) (Int.add_nonneg lo12 (Int.add_nonneg lo14 lo20)))
      (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg lo0 lo1) (Int.add_nonneg lo2 (Int.add_nonneg lo6 lo7))) (Int.add_nonneg (Int.add_nonneg lo8 lo15) (Int.add_nonneg lo16 (Int.add_nonneg lo17 lo19))))
      (by simp only [pair]; simp only [total] at mass; omega)
      (by simp only [pair, point]; omega) (by simp only [pair, point]; omega)
      (projectedBound (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg ht1 ht2) (Int.add_nonneg ht3 (Int.add_nonneg ht7 ht8))) (Int.add_nonneg (Int.add_nonneg ht9 ht23) (Int.add_nonneg ht24 (Int.add_nonneg ht25 ht29)))) (by simp only [pair, triple]; omega))
  have zero14 : pair w 14-3=0 :=
    zeroPair (a := point w 4-6) (b := point w 5-6) lo14
      (Int.add_nonneg (Int.add_nonneg lo6 lo7) (Int.add_nonneg lo8 (Int.add_nonneg lo9 lo19)))
      (Int.add_nonneg (Int.add_nonneg lo10 lo11) (Int.add_nonneg lo12 (Int.add_nonneg lo13 lo20)))
      (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg lo0 lo1) (Int.add_nonneg lo2 (Int.add_nonneg lo3 lo4))) (Int.add_nonneg (Int.add_nonneg lo5 lo15) (Int.add_nonneg lo16 (Int.add_nonneg lo17 lo18))))
      (by simp only [pair]; simp only [total] at mass; omega)
      (by simp only [pair, point]; omega) (by simp only [pair, point]; omega)
      (projectedBound (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg ht4 ht5) (Int.add_nonneg ht6 (Int.add_nonneg ht7 ht8))) (Int.add_nonneg (Int.add_nonneg ht9 ht26) (Int.add_nonneg ht27 (Int.add_nonneg ht28 ht29)))) (by simp only [pair, triple]; omega))
  have zero15 : pair w 15-3=0 :=
    zeroPair (a := point w 0-6) (b := point w 6-6) lo15
      (Int.add_nonneg (Int.add_nonneg lo0 lo1) (Int.add_nonneg lo3 (Int.add_nonneg lo6 lo10)))
      (Int.add_nonneg (Int.add_nonneg lo16 lo17) (Int.add_nonneg lo18 (Int.add_nonneg lo19 lo20)))
      (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg lo2 lo4) (Int.add_nonneg lo5 (Int.add_nonneg lo7 lo8))) (Int.add_nonneg (Int.add_nonneg lo9 lo11) (Int.add_nonneg lo12 (Int.add_nonneg lo13 lo14))))
      (by simp only [pair]; simp only [total] at mass; omega)
      (by simp only [pair, point]; omega) (by simp only [pair, point]; omega)
      (projectedBound (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg ht0 ht1) (Int.add_nonneg ht2 (Int.add_nonneg ht4 ht5))) (Int.add_nonneg (Int.add_nonneg ht7 ht10) (Int.add_nonneg ht11 (Int.add_nonneg ht13 ht16)))) (by simp only [pair, triple]; omega))
  have zero16 : pair w 16-3=0 :=
    zeroPair (a := point w 1-6) (b := point w 6-6) lo16
      (Int.add_nonneg (Int.add_nonneg lo0 lo2) (Int.add_nonneg lo4 (Int.add_nonneg lo7 lo11)))
      (Int.add_nonneg (Int.add_nonneg lo15 lo17) (Int.add_nonneg lo18 (Int.add_nonneg lo19 lo20)))
      (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg lo1 lo3) (Int.add_nonneg lo5 (Int.add_nonneg lo6 lo8))) (Int.add_nonneg (Int.add_nonneg lo9 lo10) (Int.add_nonneg lo12 (Int.add_nonneg lo13 lo14))))
      (by simp only [pair]; simp only [total] at mass; omega)
      (by simp only [pair, point]; omega) (by simp only [pair, point]; omega)
      (projectedBound (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg ht0 ht1) (Int.add_nonneg ht3 (Int.add_nonneg ht4 ht6))) (Int.add_nonneg (Int.add_nonneg ht8 ht10) (Int.add_nonneg ht12 (Int.add_nonneg ht14 ht17)))) (by simp only [pair, triple]; omega))
  have zero17 : pair w 17-3=0 :=
    zeroPair (a := point w 2-6) (b := point w 6-6) lo17
      (Int.add_nonneg (Int.add_nonneg lo1 lo2) (Int.add_nonneg lo5 (Int.add_nonneg lo8 lo12)))
      (Int.add_nonneg (Int.add_nonneg lo15 lo16) (Int.add_nonneg lo18 (Int.add_nonneg lo19 lo20)))
      (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg lo0 lo3) (Int.add_nonneg lo4 (Int.add_nonneg lo6 lo7))) (Int.add_nonneg (Int.add_nonneg lo9 lo10) (Int.add_nonneg lo11 (Int.add_nonneg lo13 lo14))))
      (by simp only [pair]; simp only [total] at mass; omega)
      (by simp only [pair, point]; omega) (by simp only [pair, point]; omega)
      (projectedBound (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg ht0 ht2) (Int.add_nonneg ht3 (Int.add_nonneg ht5 ht6))) (Int.add_nonneg (Int.add_nonneg ht9 ht11) (Int.add_nonneg ht12 (Int.add_nonneg ht15 ht18)))) (by simp only [pair, triple]; omega))
  have zero18 : pair w 18-3=0 :=
    zeroPair (a := point w 3-6) (b := point w 6-6) lo18
      (Int.add_nonneg (Int.add_nonneg lo3 lo4) (Int.add_nonneg lo5 (Int.add_nonneg lo9 lo13)))
      (Int.add_nonneg (Int.add_nonneg lo15 lo16) (Int.add_nonneg lo17 (Int.add_nonneg lo19 lo20)))
      (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg lo0 lo1) (Int.add_nonneg lo2 (Int.add_nonneg lo6 lo7))) (Int.add_nonneg (Int.add_nonneg lo8 lo10) (Int.add_nonneg lo11 (Int.add_nonneg lo12 lo14))))
      (by simp only [pair]; simp only [total] at mass; omega)
      (by simp only [pair, point]; omega) (by simp only [pair, point]; omega)
      (projectedBound (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg ht1 ht2) (Int.add_nonneg ht3 (Int.add_nonneg ht7 ht8))) (Int.add_nonneg (Int.add_nonneg ht9 ht13) (Int.add_nonneg ht14 (Int.add_nonneg ht15 ht19)))) (by simp only [pair, triple]; omega))
  have zero19 : pair w 19-3=0 :=
    zeroPair (a := point w 4-6) (b := point w 6-6) lo19
      (Int.add_nonneg (Int.add_nonneg lo6 lo7) (Int.add_nonneg lo8 (Int.add_nonneg lo9 lo14)))
      (Int.add_nonneg (Int.add_nonneg lo15 lo16) (Int.add_nonneg lo17 (Int.add_nonneg lo18 lo20)))
      (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg lo0 lo1) (Int.add_nonneg lo2 (Int.add_nonneg lo3 lo4))) (Int.add_nonneg (Int.add_nonneg lo5 lo10) (Int.add_nonneg lo11 (Int.add_nonneg lo12 lo13))))
      (by simp only [pair]; simp only [total] at mass; omega)
      (by simp only [pair, point]; omega) (by simp only [pair, point]; omega)
      (projectedBound (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg ht4 ht5) (Int.add_nonneg ht6 (Int.add_nonneg ht7 ht8))) (Int.add_nonneg (Int.add_nonneg ht9 ht16) (Int.add_nonneg ht17 (Int.add_nonneg ht18 ht19)))) (by simp only [pair, triple]; omega))
  have zero20 : pair w 20-3=0 :=
    zeroPair (a := point w 5-6) (b := point w 6-6) lo20
      (Int.add_nonneg (Int.add_nonneg lo10 lo11) (Int.add_nonneg lo12 (Int.add_nonneg lo13 lo14)))
      (Int.add_nonneg (Int.add_nonneg lo15 lo16) (Int.add_nonneg lo17 (Int.add_nonneg lo18 lo19)))
      (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg lo0 lo1) (Int.add_nonneg lo2 (Int.add_nonneg lo3 lo4))) (Int.add_nonneg (Int.add_nonneg lo5 lo6) (Int.add_nonneg lo7 (Int.add_nonneg lo8 lo9))))
      (by simp only [pair]; simp only [total] at mass; omega)
      (by simp only [pair, point]; omega) (by simp only [pair, point]; omega)
      (projectedBound (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg ht10 ht11) (Int.add_nonneg ht12 (Int.add_nonneg ht13 ht14))) (Int.add_nonneg (Int.add_nonneg ht15 ht16) (Int.add_nonneg ht17 (Int.add_nonneg ht18 ht19)))) (by simp only [pair, triple]; omega))
  have incidence : (((((pair w 0-3) + (pair w 1-3)) + ((pair w 2-3) + ((pair w 3-3) + (pair w 4-3)))) + (((pair w 5-3) + (pair w 6-3)) + ((pair w 7-3) + ((pair w 8-3) + (pair w 9-3))))) + ((((pair w 10-3) + (pair w 11-3)) + ((pair w 12-3) + ((pair w 13-3) + (pair w 14-3)))) + (((pair w 15-3) + ((pair w 16-3) + (pair w 17-3))) + ((pair w 18-3) + ((pair w 19-3) + (pair w 20-3)))))) = 3 := by
    simp only [pair]
    simp only [total] at mass
    omega
  omega


def pad (w : Nat → Int) (i : Nat) : Int := if i = 0 then w 0+11-total w else w i

theorem noSmallCover (w : Nat → Int) (mass : total w ≤ 11)
    (covers : ∀ j, j < 35 → 1 ≤ triple w j) : False := by
  have mono (i : Nat) : w i ≤ pad w i := by
    by_cases q : i = 0
    · subst i; simp only [pad, if_true]; omega
    · simp [pad, q]
  apply elevenCannotCover (pad w)
  · simp [pad, total]
    <;> omega
  · intro j hj
    have lower := covers j hj
    apply Int.le_trans lower
    have values : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 ∨ j = 30 ∨ j = 31 ∨ j = 32 ∨ j = 33 ∨ j = 34 := by omega
    rcases values with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Int.add_le_add (Int.add_le_add (mono 0) (mono 1)) (Int.add_le_add (mono 5) (mono 15))
    · exact Int.add_le_add (Int.add_le_add (mono 0) (mono 2)) (Int.add_le_add (mono 6) (mono 16))
    · exact Int.add_le_add (Int.add_le_add (mono 0) (mono 3)) (Int.add_le_add (mono 7) (mono 17))
    · exact Int.add_le_add (Int.add_le_add (mono 0) (mono 4)) (Int.add_le_add (mono 8) (mono 18))
    · exact Int.add_le_add (Int.add_le_add (mono 1) (mono 2)) (Int.add_le_add (mono 9) (mono 19))
    · exact Int.add_le_add (Int.add_le_add (mono 1) (mono 3)) (Int.add_le_add (mono 10) (mono 20))
    · exact Int.add_le_add (Int.add_le_add (mono 1) (mono 4)) (Int.add_le_add (mono 11) (mono 21))
    · exact Int.add_le_add (Int.add_le_add (mono 2) (mono 3)) (Int.add_le_add (mono 12) (mono 22))
    · exact Int.add_le_add (Int.add_le_add (mono 2) (mono 4)) (Int.add_le_add (mono 13) (mono 23))
    · exact Int.add_le_add (Int.add_le_add (mono 3) (mono 4)) (Int.add_le_add (mono 14) (mono 24))
    · exact Int.add_le_add (Int.add_le_add (mono 5) (mono 6)) (Int.add_le_add (mono 9) (mono 25))
    · exact Int.add_le_add (Int.add_le_add (mono 5) (mono 7)) (Int.add_le_add (mono 10) (mono 26))
    · exact Int.add_le_add (Int.add_le_add (mono 5) (mono 8)) (Int.add_le_add (mono 11) (mono 27))
    · exact Int.add_le_add (Int.add_le_add (mono 6) (mono 7)) (Int.add_le_add (mono 12) (mono 28))
    · exact Int.add_le_add (Int.add_le_add (mono 6) (mono 8)) (Int.add_le_add (mono 13) (mono 29))
    · exact Int.add_le_add (Int.add_le_add (mono 7) (mono 8)) (Int.add_le_add (mono 14) (mono 30))
    · exact Int.add_le_add (Int.add_le_add (mono 9) (mono 10)) (Int.add_le_add (mono 12) (mono 31))
    · exact Int.add_le_add (Int.add_le_add (mono 9) (mono 11)) (Int.add_le_add (mono 13) (mono 32))
    · exact Int.add_le_add (Int.add_le_add (mono 10) (mono 11)) (Int.add_le_add (mono 14) (mono 33))
    · exact Int.add_le_add (Int.add_le_add (mono 12) (mono 13)) (Int.add_le_add (mono 14) (mono 34))
    · exact Int.add_le_add (Int.add_le_add (mono 15) (mono 16)) (Int.add_le_add (mono 19) (mono 25))
    · exact Int.add_le_add (Int.add_le_add (mono 15) (mono 17)) (Int.add_le_add (mono 20) (mono 26))
    · exact Int.add_le_add (Int.add_le_add (mono 15) (mono 18)) (Int.add_le_add (mono 21) (mono 27))
    · exact Int.add_le_add (Int.add_le_add (mono 16) (mono 17)) (Int.add_le_add (mono 22) (mono 28))
    · exact Int.add_le_add (Int.add_le_add (mono 16) (mono 18)) (Int.add_le_add (mono 23) (mono 29))
    · exact Int.add_le_add (Int.add_le_add (mono 17) (mono 18)) (Int.add_le_add (mono 24) (mono 30))
    · exact Int.add_le_add (Int.add_le_add (mono 19) (mono 20)) (Int.add_le_add (mono 22) (mono 31))
    · exact Int.add_le_add (Int.add_le_add (mono 19) (mono 21)) (Int.add_le_add (mono 23) (mono 32))
    · exact Int.add_le_add (Int.add_le_add (mono 20) (mono 21)) (Int.add_le_add (mono 24) (mono 33))
    · exact Int.add_le_add (Int.add_le_add (mono 22) (mono 23)) (Int.add_le_add (mono 24) (mono 34))
    · exact Int.add_le_add (Int.add_le_add (mono 25) (mono 26)) (Int.add_le_add (mono 28) (mono 31))
    · exact Int.add_le_add (Int.add_le_add (mono 25) (mono 27)) (Int.add_le_add (mono 29) (mono 32))
    · exact Int.add_le_add (Int.add_le_add (mono 26) (mono 27)) (Int.add_le_add (mono 30) (mono 33))
    · exact Int.add_le_add (Int.add_le_add (mono 28) (mono 29)) (Int.add_le_add (mono 30) (mono 34))
    · exact Int.add_le_add (Int.add_le_add (mono 31) (mono 32)) (Int.add_le_add (mono 33) (mono 34))

def bit (x : Bool) : Int := if x then 1 else 0

def missing (x : Bool) : Int := if x then 0 else 1

theorem complementary (x : Bool) : bit x + missing x = 1 := by cases x <;> decide

private theorem hasMissing (a b c d : Bool) (h : (a && b && c && d) = false) :
    1 ≤ (missing a + missing b) + (missing c + missing d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [missing] at *

def ordinaryCount (e : Nat → Bool) : Int := ((((((bit (e 0)) + (bit (e 1))) + ((bit (e 2)) + (bit (e 3)))) + (((bit (e 4)) + (bit (e 5))) + ((bit (e 6)) + (bit (e 7))))) + ((((bit (e 8)) + (bit (e 9))) + ((bit (e 10)) + (bit (e 11)))) + (((bit (e 12)) + (bit (e 13))) + ((bit (e 14)) + ((bit (e 15)) + (bit (e 16))))))) + (((((bit (e 17)) + (bit (e 18))) + ((bit (e 19)) + (bit (e 20)))) + (((bit (e 21)) + (bit (e 22))) + ((bit (e 23)) + ((bit (e 24)) + (bit (e 25)))))) + ((((bit (e 26)) + (bit (e 27))) + ((bit (e 28)) + (bit (e 29)))) + (((bit (e 30)) + (bit (e 31))) + ((bit (e 32)) + ((bit (e 33)) + (bit (e 34))))))))

def blockWeights (e : Nat → Bool) (i : Nat) : Int := missing (e (34-i))

def containsOrdinaryTetrahedron (e : Nat → Bool) : Nat → Bool
  | 0 => e 3 && e 2 && e 1 && e 0
  | 1 => e 6 && e 5 && e 4 && e 0
  | 2 => e 8 && e 7 && e 4 && e 1
  | 3 => e 9 && e 7 && e 5 && e 2
  | 4 => e 9 && e 8 && e 6 && e 3
  | 5 => e 12 && e 11 && e 10 && e 0
  | 6 => e 14 && e 13 && e 10 && e 1
  | 7 => e 15 && e 13 && e 11 && e 2
  | 8 => e 15 && e 14 && e 12 && e 3
  | 9 => e 17 && e 16 && e 10 && e 4
  | 10 => e 18 && e 16 && e 11 && e 5
  | 11 => e 18 && e 17 && e 12 && e 6
  | 12 => e 19 && e 16 && e 13 && e 7
  | 13 => e 19 && e 17 && e 14 && e 8
  | 14 => e 19 && e 18 && e 15 && e 9
  | 15 => e 22 && e 21 && e 20 && e 0
  | 16 => e 24 && e 23 && e 20 && e 1
  | 17 => e 25 && e 23 && e 21 && e 2
  | 18 => e 25 && e 24 && e 22 && e 3
  | 19 => e 27 && e 26 && e 20 && e 4
  | 20 => e 28 && e 26 && e 21 && e 5
  | 21 => e 28 && e 27 && e 22 && e 6
  | 22 => e 29 && e 26 && e 23 && e 7
  | 23 => e 29 && e 27 && e 24 && e 8
  | 24 => e 29 && e 28 && e 25 && e 9
  | 25 => e 31 && e 30 && e 20 && e 10
  | 26 => e 32 && e 30 && e 21 && e 11
  | 27 => e 32 && e 31 && e 22 && e 12
  | 28 => e 33 && e 30 && e 23 && e 13
  | 29 => e 33 && e 31 && e 24 && e 14
  | 30 => e 33 && e 32 && e 25 && e 15
  | 31 => e 34 && e 30 && e 26 && e 16
  | 32 => e 34 && e 31 && e 27 && e 17
  | 33 => e 34 && e 32 && e 28 && e 18
  | 34 => e 34 && e 33 && e 29 && e 19
  | _ => false

theorem ordinaryUpper (ordinary : Nat → Bool)
    (safe : ∀ i, i < 35 → containsOrdinaryTetrahedron ordinary i = false)
        : ordinaryCount ordinary ≤ 23 := by
  by_cases already : ordinaryCount ordinary ≤ 23
  · exact already
  exfalso
  have count : 24 ≤ ordinaryCount ordinary := by omega
  have card : total (blockWeights ordinary) ≤ 11 := by
    have c0 := complementary (ordinary 0)
    have c1 := complementary (ordinary 1)
    have c2 := complementary (ordinary 2)
    have c3 := complementary (ordinary 3)
    have c4 := complementary (ordinary 4)
    have c5 := complementary (ordinary 5)
    have c6 := complementary (ordinary 6)
    have c7 := complementary (ordinary 7)
    have c8 := complementary (ordinary 8)
    have c9 := complementary (ordinary 9)
    have c10 := complementary (ordinary 10)
    have c11 := complementary (ordinary 11)
    have c12 := complementary (ordinary 12)
    have c13 := complementary (ordinary 13)
    have c14 := complementary (ordinary 14)
    have c15 := complementary (ordinary 15)
    have c16 := complementary (ordinary 16)
    have c17 := complementary (ordinary 17)
    have c18 := complementary (ordinary 18)
    have c19 := complementary (ordinary 19)
    have c20 := complementary (ordinary 20)
    have c21 := complementary (ordinary 21)
    have c22 := complementary (ordinary 22)
    have c23 := complementary (ordinary 23)
    have c24 := complementary (ordinary 24)
    have c25 := complementary (ordinary 25)
    have c26 := complementary (ordinary 26)
    have c27 := complementary (ordinary 27)
    have c28 := complementary (ordinary 28)
    have c29 := complementary (ordinary 29)
    have c30 := complementary (ordinary 30)
    have c31 := complementary (ordinary 31)
    have c32 := complementary (ordinary 32)
    have c33 := complementary (ordinary 33)
    have c34 := complementary (ordinary 34)
    simp only [ordinaryCount] at count
    change ((((((missing (ordinary 34)) + (missing (ordinary 33))) + ((missing (ordinary 32)) + (missing (ordinary 31)))) + (((missing (ordinary 30)) + (missing (ordinary 29))) + ((missing (ordinary 28)) + (missing (ordinary 27))))) + ((((missing (ordinary 26)) + (missing (ordinary 25))) + ((missing (ordinary 24)) + (missing (ordinary 23)))) + (((missing (ordinary 22)) + (missing (ordinary 21))) + ((missing (ordinary 20)) + ((missing (ordinary 19)) + (missing (ordinary 18))))))) + (((((missing (ordinary 17)) + (missing (ordinary 16))) + ((missing (ordinary 15)) + (missing (ordinary 14)))) + (((missing (ordinary 13)) + (missing (ordinary 12))) + ((missing (ordinary 11)) + ((missing (ordinary 10)) + (missing (ordinary 9)))))) + ((((missing (ordinary 8)) + (missing (ordinary 7))) + ((missing (ordinary 6)) + (missing (ordinary 5)))) + (((missing (ordinary 4)) + (missing (ordinary 3))) + ((missing (ordinary 2)) + ((missing (ordinary 1)) + (missing (ordinary 0)))))))) ≤ 11
    omega
  apply noSmallCover (blockWeights ordinary) card
  intro j bound
  have values : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 ∨ j = 30 ∨ j = 31 ∨ j = 32 ∨ j = 33 ∨ j = 34 := by omega
  rcases values with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hasMissing (ordinary 34) (ordinary 33) (ordinary 29) (ordinary 19) (safe 34 (by decide))
  · exact hasMissing (ordinary 34) (ordinary 32) (ordinary 28) (ordinary 18) (safe 33 (by decide))
  · exact hasMissing (ordinary 34) (ordinary 31) (ordinary 27) (ordinary 17) (safe 32 (by decide))
  · exact hasMissing (ordinary 34) (ordinary 30) (ordinary 26) (ordinary 16) (safe 31 (by decide))
  · exact hasMissing (ordinary 33) (ordinary 32) (ordinary 25) (ordinary 15) (safe 30 (by decide))
  · exact hasMissing (ordinary 33) (ordinary 31) (ordinary 24) (ordinary 14) (safe 29 (by decide))
  · exact hasMissing (ordinary 33) (ordinary 30) (ordinary 23) (ordinary 13) (safe 28 (by decide))
  · exact hasMissing (ordinary 32) (ordinary 31) (ordinary 22) (ordinary 12) (safe 27 (by decide))
  · exact hasMissing (ordinary 32) (ordinary 30) (ordinary 21) (ordinary 11) (safe 26 (by decide))
  · exact hasMissing (ordinary 31) (ordinary 30) (ordinary 20) (ordinary 10) (safe 25 (by decide))
  · exact hasMissing (ordinary 29) (ordinary 28) (ordinary 25) (ordinary 9) (safe 24 (by decide))
  · exact hasMissing (ordinary 29) (ordinary 27) (ordinary 24) (ordinary 8) (safe 23 (by decide))
  · exact hasMissing (ordinary 29) (ordinary 26) (ordinary 23) (ordinary 7) (safe 22 (by decide))
  · exact hasMissing (ordinary 28) (ordinary 27) (ordinary 22) (ordinary 6) (safe 21 (by decide))
  · exact hasMissing (ordinary 28) (ordinary 26) (ordinary 21) (ordinary 5) (safe 20 (by decide))
  · exact hasMissing (ordinary 27) (ordinary 26) (ordinary 20) (ordinary 4) (safe 19 (by decide))
  · exact hasMissing (ordinary 25) (ordinary 24) (ordinary 22) (ordinary 3) (safe 18 (by decide))
  · exact hasMissing (ordinary 25) (ordinary 23) (ordinary 21) (ordinary 2) (safe 17 (by decide))
  · exact hasMissing (ordinary 24) (ordinary 23) (ordinary 20) (ordinary 1) (safe 16 (by decide))
  · exact hasMissing (ordinary 22) (ordinary 21) (ordinary 20) (ordinary 0) (safe 15 (by decide))
  · exact hasMissing (ordinary 19) (ordinary 18) (ordinary 15) (ordinary 9) (safe 14 (by decide))
  · exact hasMissing (ordinary 19) (ordinary 17) (ordinary 14) (ordinary 8) (safe 13 (by decide))
  · exact hasMissing (ordinary 19) (ordinary 16) (ordinary 13) (ordinary 7) (safe 12 (by decide))
  · exact hasMissing (ordinary 18) (ordinary 17) (ordinary 12) (ordinary 6) (safe 11 (by decide))
  · exact hasMissing (ordinary 18) (ordinary 16) (ordinary 11) (ordinary 5) (safe 10 (by decide))
  · exact hasMissing (ordinary 17) (ordinary 16) (ordinary 10) (ordinary 4) (safe 9 (by decide))
  · exact hasMissing (ordinary 15) (ordinary 14) (ordinary 12) (ordinary 3) (safe 8 (by decide))
  · exact hasMissing (ordinary 15) (ordinary 13) (ordinary 11) (ordinary 2) (safe 7 (by decide))
  · exact hasMissing (ordinary 14) (ordinary 13) (ordinary 10) (ordinary 1) (safe 6 (by decide))
  · exact hasMissing (ordinary 12) (ordinary 11) (ordinary 10) (ordinary 0) (safe 5 (by decide))
  · exact hasMissing (ordinary 9) (ordinary 8) (ordinary 6) (ordinary 3) (safe 4 (by decide))
  · exact hasMissing (ordinary 9) (ordinary 7) (ordinary 5) (ordinary 2) (safe 3 (by decide))
  · exact hasMissing (ordinary 8) (ordinary 7) (ordinary 4) (ordinary 1) (safe 2 (by decide))
  · exact hasMissing (ordinary 6) (ordinary 5) (ordinary 4) (ordinary 0) (safe 1 (by decide))
  · exact hasMissing (ordinary 3) (ordinary 2) (ordinary 1) (ordinary 0) (safe 0 (by decide))

#print axioms elevenCannotCover
#print axioms ordinaryUpper
end FleetHelpers.OrdinarySeven
