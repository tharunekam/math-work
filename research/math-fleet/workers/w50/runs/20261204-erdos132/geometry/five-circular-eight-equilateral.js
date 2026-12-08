'use strict';
const {primitiveZ,gcdZ,divZ}=require('./six-higher-model-nine-projection.js');
const {onlyNondegenerate,commonProjection}=require('./six-higher-model-three-step-projection.js');
function equilateralFive(Pencil){const K=Pencil(),{m,one,add,sub,mul}=K,t=m(1,0),s=m(0,1),T=m(2,0,3n),V=m(0,2,3n),du=add(one,T),dv=add(one,V),cx=sub(one,T),cy=add(t,t),vx=sub(one,V),vy=add(s,s),L=mul(du,dv);
 const sc=(p,n)=>mul(p,m(0,0,BigInt(n))),old=[sc(L,3)];function spokes(X,Y,D){const cx=mul(D,X),cy=mul(D,Y);return [sub(sc(L,2),sc(cx,2)),sub(add(sc(L,2),cx),sc(cy,3)),add(sc(L,2),cx,sc(cy,3))];}
 old.push(...spokes(cx,cy,dv),...spokes(vx,vy,du),sub(sc(L,2),sc(add(mul(cx,vx),sc(mul(cy,vy),3)),2)));const records=[];for(let i=0;i<8;i++)for(let j=0;j<8;j++)for(let k=0;k<8;k++)records.push({word:[i,j,k]});
 function build(w){const [a,b,c]=w.map(i=>old[i]),S=add(a,b,c),X=sub(add(b,c),sc(a,2)),Y=sub(c,b),r=sub(add(mul(X,X),sc(mul(Y,Y),3)),sc(mul(L,sub(S,sc(L,3))),12));
 const tests=(cx,cy,d)=>old.map(h=>sub(mul(sub(S,sc(h,3)),d),add(mul(X,cx),sc(mul(Y,cy),3))));return {r,off:sub(S,sc(L,6)),central:one,options:[tests(cx,cy,du),tests(vx,vy,dv)]};}
 return {K:{...K,D:old},denominator:L,records,build};}
function rationalSupport(p){p=primitiveZ(p);if(p.length<=1)return [];const d=p.slice(1).map((v,i)=>v*BigInt(i+1));p=divZ(p,gcdZ(p,d));for(const c of [0n,2n,-2n]){const t=divZ(p,[c,1n]);if(t!==null)p=t;}return p.length>1?primitiveZ(p):[];}
function equilateralProject(kernel,id){const {K,build,records}=kernel,w=records[id].word,z=build(w),ex=[K.rect(kernel.denominator),K.rect(z.off)];if(!z.off.size)return {id,word:w,cosinePolynomials:[]};for(const d of K.D)ex.push(K.rect(d));for(let i=0;i<8;i++)for(let j=0;j<i;j++)ex.push(K.rect(K.sub(K.D[i],K.D[j])));
 const G=z.options.map(g=>g.map(q=>K.rect(q))),seeds=z.r.size?[K.rect(z.r)]:G.find(q=>q.every(p=>p.length));if(!seeds)return {id,word:w,wild:true};const polys=new Map();for(let p of seeds){p=onlyNondegenerate(p,ex);if(!p.length)continue;const v=commonProjection(p,G,[],true,rationalSupport);if(v===null)return {id,word:w,wild:true};for(const q of v)polys.set(q.join(),q);}return {id,word:w,halfAnglePolynomials:[...polys.values()]};}
module.exports={equilateralFive,equilateralProject,rationalSupport};
if(require.main===module){const K=equilateralFive(require('./high-model-zero/pencil.js').modelZeroPencil);console.log(JSON.stringify(equilateralProject(K,Number(process.argv[2]))));}
