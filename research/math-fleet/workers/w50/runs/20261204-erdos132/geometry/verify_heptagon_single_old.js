const {seventhRealField}=require('./heptagon_real_field.js');
function heptagonSingleOld(missing,chord,F){
 const {I,h,O,one,add,sc,sub,mul,trim,A,S,U,M,key,eq,gcd,quo,restrict,exclude}=F;
 const N=(x,y)=>A(A(M(x,x),S(M(x,y),h)),M(y,y)),nk=(x,y)=>add(add(mul(x,x),mul(h,mul(x,y))),mul(y,y));
 const D0=sub(I(4),mul(h,h)),D=[one,O,D0],vertices=[[one,O]];
 for(let i=1;i<=7;i++){const [x,y]=vertices.at(-1);vertices.push([sc(y,-1),add(x,mul(h,y))]);}if(!eq(vertices.pop(),[one,O]))throw Error('vertex cycle');
 const normal=v=>[add(sc(v[0],2),mul(h,v[1])),add(mul(h,v[0]),sc(v[1],2))];
 const dc=i=>vertices[i].map((a,j)=>sub(vertices[0][j],a)),v=dc(chord),B=[sc(add(mul(h,v[0]),sc(v[1],2)),-1),add(sc(v[0],2),mul(h,v[1]))],sq=i=>nk(...dc(i));
 const [px,py]=v.map((a,i)=>A(S(D,vertices[0][i]),trim([a,sc(B[i],2),sc(mul(D0,a),-1)])));
 const old=[1,2,3].map(i=>S(D,sq(i))),R=sq(chord),pins=[0,1,2,3,4,5,6].filter(i=>i!==missing),K=[...old];
 for(const j of pins.slice(1)){const [u,w]=normal(dc(j));K.push(A(S(D,R),A(S(px,u),S(py,w))));}
 const [av,bv]=pins.slice(1,3).map(i=>normal(dc(i)).map(z=>sc(z,-1))),det=sub(mul(av[0],bv[1]),mul(av[1],bv[0])),gD=S(D,det),g2D=S(gD,det);
 const breaks=[D,...K];for(let a=0;a<8;a++)for(let b=0;b<a;b++)breaks.push(U(K[a],K[b]));
 const rows=[];
 for(let a=0;a<8;a++)for(let b=0;b<8;b++)for(let c=0;c<8;c++){
 const l=U(K[a],K[b]),w=U(K[a],K[c]),x=U(S(l,bv[1]),S(w,av[1])),y=U(S(w,av[0]),S(l,bv[0])),z=S(K[a],det);
 let L=restrict(null,[U(N(U(x,gD),y),M(g2D,K[a]))]);if(L&&!L.length)continue;
 for(const i of pins.slice(3)){const [j,k]=normal(dc(i)),pred=A(z,A(S(x,j),S(y,k)));L=restrict(L,K.map(g=>U(pred,S(g,det))));if(L&&!L.length)break;}
 if(L&&!L.length)continue;
 const toP=N(U(x,S(px,det)),U(y,S(py,det)));L=restrict(L,K.map(g=>U(toP,M(g2D,g))));if(L&&!L.length)continue;
 for(const f of [U(N(x,y),M(gD,gD)),...breaks]){L=exclude(L,f);if(L&&!L.length)break;}
 if(L===null||L.length)rows.push({abc:[a,b,c],L});}
 const factors=[];for(const r of rows)for(let f of(r.L||[])){for(let i=0;i<factors.length&&f.length>1;i++){const g=factors[i],d=gcd(f,g);if(d.length<2)continue;f=quo(f,d);if(!eq(d,g)){factors[i]=d;factors.push(quo(g,d));}}if(f.length>1)factors.push(f);}
 const generic=rows.filter(r=>r.L===null).length;
 const strata=factors.map(f=>({f:key(f),count:rows.filter(r=>r.L===null||r.L.some(g=>eq(gcd(g,f),f))).length}));
 return {missing,chord,triples:rows.length,generic,strata,totalUpper:7+Math.max(generic,...strata.map(v=>v.count))};
}

const assert=require('node:assert/strict');
const F=seventhRealField();for(const m of [1,2,3])for(const r of [1,2,3]){const z=heptagonSingleOld(m,r,F);assert.equal(z.generic,0);assert(z.totalUpper<17);console.log(JSON.stringify(z));}
