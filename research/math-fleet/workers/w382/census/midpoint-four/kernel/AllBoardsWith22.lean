import BoardWith22000
import BoardWith22001
import BoardWith22002
import BoardWith22003
import BoardWith22004
import BoardWith22005
import BoardWith22006
import BoardWith22007
import BoardWith22008
import BoardWith22009
import BoardWith22010
import BoardWith22011

namespace Erdos142Interval90.SparseMidpoint.FourSites
open Erdos142Interval90.SparseMidpoint

theorem all_cover : Every AttainsForty rightWords22 :=
  (every_append cover000 (every_append cover001 (every_append cover002 (every_append cover003 (every_append cover004 (every_append cover005 (every_append cover006 (every_append cover007 (every_append cover008 (every_append cover009 (every_append cover010 cover011)))))))))))

theorem all_room : rightWords22.all suffixRoom = true := by
  simp only [rightWords22,List.all_append,room000,room001,room002,room003,room004,room005,room006,room007,room008,room009,room010,room011,Bool.and_self]

#print axioms all_room
#print axioms all_cover
end Erdos142Interval90.SparseMidpoint.FourSites
