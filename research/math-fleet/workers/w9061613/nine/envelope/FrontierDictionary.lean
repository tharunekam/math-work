import FrontierData00
import FrontierData01
import FrontierData02
import FrontierData03
import FrontierData04
import FrontierData05
import FrontierData06
import FrontierData07
import FrontierData08
import FrontierData09
import FrontierData10
import FrontierData11
import FrontierData12
import FrontierData13
import FrontierData14
import FrontierData15
import FrontierData16
import FrontierData17
import FrontierData18
import FrontierData19
import FrontierData20
import FrontierData21
import FrontierData22
import FrontierData23
import FrontierData24
import FrontierData25
import FrontierData26
import FrontierData27
import FrontierData28
import FrontierData29
import FrontierData30
import FrontierData31
import FrontierData32

namespace PentominoOrdinaryFrontier

def bucket (b : Nat) : List Entry :=
  match b/256 with
  | 0 => (data0[b%256]?).getD []
  | 1 => (data1[b%256]?).getD []
  | 2 => (data2[b%256]?).getD []
  | 3 => (data3[b%256]?).getD []
  | 4 => (data4[b%256]?).getD []
  | 5 => (data5[b%256]?).getD []
  | 6 => (data6[b%256]?).getD []
  | 7 => (data7[b%256]?).getD []
  | 8 => (data8[b%256]?).getD []
  | 9 => (data9[b%256]?).getD []
  | 10 => (data10[b%256]?).getD []
  | 11 => (data11[b%256]?).getD []
  | 12 => (data12[b%256]?).getD []
  | 13 => (data13[b%256]?).getD []
  | 14 => (data14[b%256]?).getD []
  | 15 => (data15[b%256]?).getD []
  | 16 => (data16[b%256]?).getD []
  | 17 => (data17[b%256]?).getD []
  | 18 => (data18[b%256]?).getD []
  | 19 => (data19[b%256]?).getD []
  | 20 => (data20[b%256]?).getD []
  | 21 => (data21[b%256]?).getD []
  | 22 => (data22[b%256]?).getD []
  | 23 => (data23[b%256]?).getD []
  | 24 => (data24[b%256]?).getD []
  | 25 => (data25[b%256]?).getD []
  | 26 => (data26[b%256]?).getD []
  | 27 => (data27[b%256]?).getD []
  | 28 => (data28[b%256]?).getD []
  | 29 => (data29[b%256]?).getD []
  | 30 => (data30[b%256]?).getD []
  | 31 => (data31[b%256]?).getD []
  | 32 => (data32[b%256]?).getD []
  | _ => []

end PentominoOrdinaryFrontier
