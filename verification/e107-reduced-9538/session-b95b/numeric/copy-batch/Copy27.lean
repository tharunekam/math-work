import CopyCore
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace E107Copy91

private def packet27 : List String := ["'PLxh?}*2w%^&+'N;XO3cnk/j4VqinIZ","n,Uy)n[F9kLWt1d@,_s*z0@hQQ`+ngE<","z@lB&lI]DpX3ymo/H&f2F]@}(RbB61)(","M4p7nb`00l%PcE<dMzj%R'/fZucb%&:b","a.+=tnYT0,Y*u@v[-C@[L>UXgTIEv*<[","Z,[<^TRy>{n^.g5mP>*/'BZ<d<b0vBU5","sEsZZPs^,N<J[?QVT{VC7&'yUr_ibP{G","uc+#Y1c%+-S1m4,05=FW8hl;*l&=*WDo","nrxt/=608F:I:767/`/='.0WlR(Oq[R?","A(H[Li:R;#fOK?cY+C]7[9;{{6q+$u$6","+]Yh_u@I|#>>((7bU=dF%#7h^16/vS$F","+N/z}uYm,A~+7ZOh#TW($#MbBiM;#c|#","[t4=FW"]

theorem fallback27 : Refuted 27 :=
  certified 27 [2,212,395,550,683,792,882,955,1011,1053,1082,1103,1115,1121] packet27 (by decide +kernel) (by decide +kernel)
#print axioms fallback27
end E107Copy91
