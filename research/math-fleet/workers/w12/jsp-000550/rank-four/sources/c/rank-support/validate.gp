chkpts43=List();
{
for(i=1,#cc43,
  my(row=cc43[i],xx=nfbasistoalg(bn,Col(row[2]))/row[1],ys=nfroots(bn,zz^2+(sm43.a1*xx+sm43.a3)*zz-(((xx+sm43.a2)*xx+sm43.a4)*xx+sm43.a6)));
  if(#ys, my(pt=[xx,ys[1]],orig=from_small43(pt)); if(!ellisoncurve(sm43,pt)||!ellisoncurve(E43,orig)||to_small43(orig)!=pt,error("curve check"));
    listput(chkpts43,orig);print("FOUND ",[row,Vec(nfalgtobasis(bn,ys[1]))]),print("NONSQUARE ",row)));
}
