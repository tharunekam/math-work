\\ Load export.gp first. Verify the exact unit lists used on the small sides.
{
for(i=1,3,my(f=[inn6,out6,ten10][i],b=bnfinit(f,1),full=(i==1),flag);
 if(i==3,next);
 if(i==1,flag=bnfcertify(b),flag=bnfcertify(b,1));if(flag!=1,error("small field certificate failed"));
 print("CERT ",[i,b.no,full,flag,vector(#b.fu,j,encB(b.fu[j],poldegree(f)))]);
);
}
