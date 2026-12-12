import Init
private def Jr (n:Nat):List Nat->Nat
 | k::v::xs=>
   let l:=if k=0 then Nat.log2 v else k
   Jr ((n<<<l)+(if k=0 then v%(1<<<l) else (n>>> (v-l))%(1<<<l))) xs
 | _=>n
