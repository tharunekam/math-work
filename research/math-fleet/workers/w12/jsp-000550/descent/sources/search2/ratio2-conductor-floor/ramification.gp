D=nfinit(x^6+10*x^4-10*x^3+4*x+10);
if(D.disc!=-2^8*5^5*509,error("discriminant"));
{for(i=1,3,my(p=[2,5,509][i],v=idealprimedec(D,p),e=vecsort(vector(#v,j,[v[j].e,v[j].f])));if(sum(j=1,#v,v[j].e*v[j].f)!=6,error("degree six"));print([p,e]));}
