\\ Initial square roots are found by enumerating exactly the 64 units mod pi^7.
rootPr=idealprimedec(nf2,2);if(#rootPr!=1||rootPr[1][3]!=6||rootPr[1][4]!=1,error("wrong sextic 2-adic type"));rootPr=rootPr[1];ur=nfbasistoalg(nf2,rootPr[2]);
units64=vector(64,k,1+sum(j=1,6,bittest(k-1,j-1)*ur^j));
field45=nfinit(p45);fieldPs=idealprimedec(field45,2);cache45=vector(#fieldPs,i,my(pr=fieldPs[i]);[pr,nfbasistoalg(field45,pr[2]),idealstar(field45,idealpow(field45,pr,2*pr[3]+1),1,2)]);
edgeMasks=[0,655672,1613868,3170616,8404992,9625876,10018860,11043092];
localBit45(y,line)={my(pr=line[1],v=idealval(field45,y,pr),l=ideallog(field45,y/line[2]^v,line[3]));return(concat([v%2],vector(#l,i,if(line[3].cyc[i]%2,0,l[i]%2))));}
globalChars=vector(#cache45,j,my(cols=vector(#Vkn,k,localBit45(Vkn[k],cache45[j])));vector(#edgeMasks,i,sum(k=1,#Vkn,bittest(edgeMasks[i],k-1)*cols[k])%2));
roundRoot(z)={my(b=nfalgtobasis(nf2,z),w=valuation(denominator(b),2));return(nfbasistoalg(nf2,lift(Mod(2^w*b,2^29)))/2^w);}
rootReview(z)={my(n=idealval(nf2,z,rootPr));if(n%2,return([]));my(a=z/ur^n,r=0,found=0);
 for(i=1,64,if(idealval(nf2,units64[i]^2-a,rootPr)>=13,r=units64[i];found=1;break));if(!found,return([]));
 for(i=1,8,if(idealval(nf2,r^2-a,rootPr)>80,break);r=roundRoot((r+a/r)/2));
 r=roundRoot(r*ur^(n/2));my(err=idealval(nf2,r^2-z,rootPr));if(err<=n+62,error("root precision"));return([r,err]);}
varRes=varhigher("resultantvar",vr45);
resReview(h)={my(u=subst(lift(h),x,rr45),s=trace(u),p=norm(u),t=trace(s)-s,q=trace(p)-p);my(z=polresultant(varRes^2-s*varRes+p,varRes^2+t*varRes+q,varRes),r=lift(z));if(poldegree(r,vs45)>0,error("noninvariant resultant"));return(polcoef(r,0,vs45));}
reviewDisk(iv,a,depth=8) = {
 my(den=-18-theta2,aa=if(iv,9-a*theta2,9*a-theta2),cand=List());
 for(j=1,8,my(c=[1,-1,5,-5,2,-2,10,-10][j],A=c*aa/den,n=idealval(nf2,A,rootPr),var=6*depth+idealval(nf2,c/den,rootPr)+if(iv,idealval(nf2,theta2,rootPr),0));
 if(var<=n+12,error("input squareclass not constant"));my(r=rootReview(A));if(!#r,next);
 my(h=resReview(r[1]),er=(min(r[2],var)+n-6)/6,alive=[1..#edgeMasks]);for(k=1,#cache45,my(pr=fieldPs[k],v=idealval(field45,h,pr));if(v/pr[3]+2>=er,next);my(ch=localBit45(h,cache45[k]));alive=select(i->globalChars[k][i]==ch,alive));
 for(k=1,#alive,listput(cand,edgeMasks[alive[k]])));
 return(Set(Vec(cand)));}
for(iv=0,1,forstep(a=0,252,4,print("INDEPENDENT EDGE ",[iv,a,reviewDisk(iv,a)])));
for(i=1,3,my(v=[[-2,0],[-1/2,9625876],[-16/5,10018860]][i],r=reviewDisk(0,v[1],30));if(!setsearch(r,v[2]),error("control failed"));print("KNOWN EDGE ",[v[1],r]));
