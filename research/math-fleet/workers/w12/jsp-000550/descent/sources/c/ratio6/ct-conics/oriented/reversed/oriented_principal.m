// Discovery only. Any printed generator is checked by an exact ideal equality.
SetClassGroupBounds("GRH");
R<t> := PolynomialRing(Rationals());
L<v> := NumberField(R![451674629902790397045, -290954008812087658350, -96569273065522228245, -47602400011184241000, 167368055849572147515, 27025414777056984930, 3818844262120112055, -5823906422045382000, -582883197493364955, -286486127182961790, 128610113647097591, -835123162719880, 5266241026862835, -1494975201118670, 114821906031715, -49417491871328, 8212773956135, -584109110010, 221635122465, -21954319160, 240191705, -511691530, 8038565, 3267920, 355775, 96358, -15555, -600, -135, -10, 1]);
O := MaximalOrder(L);
p := 621077860407229;
S := [];
for pair in Factorization(3*O) do
 P := pair[1];
 if Norm(P) ne 3 or pair[2] ne 2 then continue; end if;
 for r in [0,1] do
  if Valuation(O!(v-r),P) eq 1 and Valuation(O!((v-r)^2-3),P) gt 2 then Append(~S,P); end if;
 end for;
end for;
T := [ideal<O | p, O!(v-a)> : a in [221284945804110,380376825845863]];
assert #S eq 2 and S[1] ne S[2] and T[1] ne T[2];
assert &and[Norm(Q) eq p : Q in T];
assert &and[Norm(P*Q) eq 3*p : P in S,Q in T];
print "C6 absolute low-conductor field, four exact oriented ideals ready", Degree(L),3*p;
for P in S do
 for Q in T do
  J := P*Q;
  ok,g := IsPrincipal(J);
  if ok then
   assert g*O eq J;
   print "C6 ORIENTED PRINCIPAL GENERATOR",Index(S,P),Index(T,Q),Eltseq(L!g);
   quit;
  end if;
 end for;
end for;
print "No integral principal orientation found under the discovery class bound";
