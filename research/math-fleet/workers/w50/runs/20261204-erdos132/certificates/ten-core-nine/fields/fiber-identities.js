'use strict';
function scalarGcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b];}return a;}
function fraction(a,b=1n){
  if(!b)throw Error('zero rational denominator');
  const g=scalarGcd(a,b)*(b<0n?-1n:1n);return [a/g,b/g];
}
function parse(s){const parts=String(s).split('/');return fraction(BigInt(parts[0]),BigInt(parts[1]||1));}
function field(f){
 const degree=f.length-1,coeff=f.map(parse);
 if(coeff[degree][0]!==1n||coeff[degree][1]!==1n)throw Error('expected monic polynomial');
 const L=coeff.reduce((d,[,b])=>d*b/scalarGcd(d,b),1n);
 const P=coeff.map(([a,b],i)=>a*L**BigInt(degree-i)/b);
 for(let i=0;i<=degree;i++)if(P[i]*coeff[i][1]!==coeff[i][0]*L**BigInt(degree-i))throw Error('nonintegral polynomial');
 function value(v,d=1n){
   while(v.length&&v.at(-1)===0n)v.pop();
   if(!d)throw Error('zero denominator');
   if(!v.length)return {v:[],d:1n};
   const g=v.reduce(scalarGcd,d)*(d<0n?-1n:1n);
   return {v:v.map(t=>t/g),d:d/g};
 }
 const zero=value([]),one=value([1n]),two=value([2n]),four=value([4n]);
 const isZero=a=>!a.v.length;
 const eq=(a,b)=>a.d===b.d&&a.v.length===b.v.length&&a.v.every((x,i)=>x===b.v[i]);
 const neg=a=>({v:a.v.map(x=>-x),d:a.d});
 function add(a,b){const g=scalarGcd(a.d,b.d),ad=a.d/g,bd=b.d/g;
   return value(Array.from({length:Math.max(a.v.length,b.v.length)},(_,i)=>(a.v[i]||0n)*bd+(b.v[i]||0n)*ad),a.d*bd);}
 const sub=(a,b)=>add(a,neg(b));
 function mul(a,b){if(isZero(a)||isZero(b))return zero;
   const v=Array(a.v.length+b.v.length-1).fill(0n);
   for(let i=0;i<a.v.length;i++)for(let j=0;j<b.v.length;j++)v[i+j]+=a.v[i]*b.v[j];
   for(let i=v.length-1;i>=degree;i--){const c=v[i];for(let j=0;j<degree;j++)v[i-degree+j]-=c*P[j];}
   return value(v.slice(0,degree),a.d*b.d);
 }
 const invCache=new Map();
 function inv(a){
   if(isZero(a))throw Error('zero field divisor');
   if(a.v.length===1)return value([a.d],a.v[0]);
   const k=a.v.join(',')+'/'+a.d;if(invCache.has(k))return invCache.get(k);
   const cols=Array.from({length:degree},(_,j)=>mul(a,value([...Array(j).fill(0n),1n])));
   const M=Array.from({length:degree},(_,i)=>[...cols.map(c=>[c.v[i]||0n,c.d]),[i===0?1n:0n,1n]]);
   for(let j=0;j<degree;j++){
     let p=j;while(p<degree&&M[p][j][0]===0n)p++;if(p===degree)throw Error('reducible field');
     [M[j],M[p]]=[M[p],M[j]];const pivot=M[j][j];
     for(let k=j;k<=degree;k++)M[j][k]=fraction(M[j][k][0]*pivot[1],M[j][k][1]*pivot[0]);
     for(let i=0;i<degree;i++)if(i!==j&&M[i][j][0]){
       const factor=M[i][j];for(let k=j;k<=degree;k++){
         const [a,b]=M[i][k],[c,d]=M[j][k],[s,t]=factor;M[i][k]=fraction(a*d*t-c*s*b,b*d*t);
       }
     }
   }
   const ans=M.map(r=>r[degree]),d=ans.reduce((c,[,h])=>c*h/scalarGcd(c,h),1n);
   const v=value(ans.map(([a,b])=>a*(d/b)),d);
   if(!eq(mul(v,a),one))throw Error('incorrect inverse');invCache.set(k,v);return v;
 }
 const div=(a,b)=>mul(a,inv(b));
 function coefficients(xs){let ans=zero;for(let i=0;i<xs.length;i++){const [a,b]=parse(xs[i]);ans=add(ans,value([...Array(i).fill(0n),a],b*L**BigInt(i)));}return ans;}
 function residue(a,F,z){const p=BigInt(F.p),w=F.times(Number(L%p),z);return F.div(F.evalPoly(a.v.map(x=>F.m(Number(x%p))),w),F.m(Number(a.d%p)));}
 return {zero,one,two,four,eq,isZero,neg,add,sub,mul,div,inv,coefficients,residue};
}
function gramBasis(pattern,labels,K){
 const n=(1+Math.sqrt(1+8*pattern.length))/2;
 if(!Number.isInteger(n))throw Error('incorrect pair count');
 const D=Array.from({length:n},()=>Array(n).fill(K.zero));let pos=0;
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
   const label=labels[pattern[pos++]];
   if(label===undefined)throw Error('missing distance label');
   D[i][j]=D[j][i]=label;
 }
 for(let i=1;i<n;i++)for(let j=i+1;j<n;j++){
   const sum=K.sub(K.add(D[0][i],D[0][j]),D[i][j]);
   const determinant=K.sub(K.mul(K.four,K.mul(D[0][i],D[0][j])),K.mul(sum,sum));
   if(!K.isZero(determinant))return [i,j];
 }
 return null;
}
function exactShape(pattern,rec,basis){
 const K=field(rec.f),{zero,add,sub,mul,div}=K,labels=rec.lengths.map(K.coefficients);
 const n=(1+Math.sqrt(1+8*pattern.length))/2;
 if(!Number.isInteger(n))throw Error('incorrect pair count');
 const D=Array.from({length:n},()=>Array(n).fill(zero));let pos=0;
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)D[i][j]=D[j][i]=labels[pattern[pos++]];
 const G=D.map((row,i)=>row.map((d,j)=>div(sub(add(D[0][i],D[0][j]),d),K.two)));
 const [u,v]=basis,A=G[u][u],B=G[v][v],C=G[u][v],delta=sub(mul(A,B),mul(C,C));
 const pins=G.map(row=>[div(sub(mul(B,row[u]),mul(C,row[v])),delta),div(sub(mul(A,row[v]),mul(C,row[u])),delta)]);
 const diff=(x,y)=>[sub(x[0],y[0]),sub(x[1],y[1])];
 const linear=x=>[add(mul(A,x[0]),mul(C,x[1])),add(mul(C,x[0]),mul(B,x[1]))];
 const dot=(x,y)=>{const l=linear(x);return add(mul(l[0],y[0]),mul(l[1],y[1]));};
 const dist=(x,y)=>{const e=diff(x,y);return dot(e,e);};
 for(let i=0;i<n;i++)for(let j=0;j<i;j++)if(!K.eq(dist(pins[i],pins[j]),D[i][j]))throw Error('exact placement disagrees');
 return {K,pins,labels,delta,D,linear,diff,dot,dist};
}
function verifyFibers(pattern,rec,cell,strictSpokes=false,observe=null){
 const shape=exactShape(pattern,rec,cell.basis),{K,pins,labels,delta,D,linear,diff,dot,dist}=shape;
 const {zero,two,four,eq,isZero,neg,mul,add,sub,div}=K,{F,p,z}=cell;
 const red=x=>K.residue(x,F,z);
 function pairInfo(g){
   const B=pins[g.i],V=diff(pins[g.j],B),l=linear(V),S=D[g.i][g.j],den=mul(two,S);
   const P=g.kind==='mixed'?pins[g.k]:B;
   const h=g.kind==='mixed'?sub(S,mul(two,dot(diff(P,B),V))):add(sub(labels[g.f],labels[g.g]),S);
   const H=div(sub(mul(four,mul(S,labels[g.f])),mul(h,h)),delta);
   const center=[add(P[0],div(mul(h,V[0]),den)),add(P[1],div(mul(h,V[1]),den))],step=[div(neg(l[1]),den),div(l[0],den)];
   return {center,step,H,root:g.root};
 }
 function center(g){
   const P=pins[g.i],v=diff(pins[g.j],P),w=diff(pins[g.k],P),[a,b]=linear(v),[c,d]=linear(w);
   const det=sub(mul(a,d),mul(b,c)),S=D[g.i][g.j],T=D[g.i][g.k],den=mul(two,det);
   return [add(P[0],div(sub(mul(S,d),mul(T,b)),den)),add(P[1],div(sub(mul(a,T),mul(c,S)),den))];
 }
 let omitted=0,tangencies=0,generators=0;
 const n=pins.length;
 if(n-2*((cell.cap??9)-labels.length)<1){
   const directions=[];
   for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)directions.push(diff(pins[j],pins[i]));
   for(let j=0;j<directions.length;j++)for(let i=0;i<j;i++){
     const [a,b]=directions[i],[c,d]=directions[j],det=sub(mul(a,d),mul(b,c));
     if(!red(det)&&!isZero(det))throw Error('two distinct bisector directions collided');
   }
 }
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){
   const v=diff(pins[j],pins[i]),w=diff(pins[k],pins[i]),det=sub(mul(v[0],w[1]),mul(v[1],w[0]));
   if(!red(det)){omitted++;if(!isZero(det))throw Error('noncollinear triangle collapsed');}
 }
 for(const bucket of cell.all){
   const pinIndex=cell.pins.findIndex(q=>q[0]===bucket.x[0]&&q[1]===bucket.x[1]);
   const circumstance=bucket.gen.find(g=>g.kind==='center');
   const cross=bucket.gen.find(g=>g.kind==='cross');
   function intersectBisectors(g){
     const [a,b]=linear(diff(pins[g.j],pins[g.i])),[c,d]=linear(diff(pins[g.l],pins[g.k]));
     const h=sub(D[g.j][0],D[g.i][0]),t=sub(D[g.l][0],D[g.k][0]),den=mul(two,sub(mul(a,d),mul(b,c)));
     return [div(sub(mul(h,d),mul(t,b)),den),div(sub(mul(a,t),mul(c,h)),den)];
   }
   const fixed=pinIndex>=0?pins[pinIndex]:circumstance?center(circumstance):cross?intersectBisectors(cross):null;
   const origin=fixed?{center:fixed,step:[zero,zero],H:zero,root:0}:pairInfo(bucket.gen[0]);
   const {center:o,step:s,H,root}=origin;
   for(let i=0;i<2;i++){if(F.add(red(o[i]),F.scale(root,red(s[i])))!==bucket.x[i])throw Error('residue mismatch');}
   const ss=dot(s,s), spokes=pins.map(P=>{const v=diff(o,P);return [add(dot(v,v),mul(H,ss)),mul(two,dot(v,s))];});
   function vanishes(a,b){
     if(isZero(b))return isZero(a);
     if(!eq(mul(a,a),mul(H,mul(b,b))))return false;
     const t=div(neg(a),b);return red(t)===root;
   }
   function spoke(i,q){return vanishes(sub(spokes[i][0],q),spokes[i][1]);}
   function equalSpokes(i,j){return vanishes(sub(spokes[i][0],spokes[j][0]),sub(spokes[i][1],spokes[j][1]));}
   if(strictSpokes){
     const residues=cell.pins.map(P=>cell.dist(P,bucket.x));
     for(let i=0;i<n;i++){
       const j=cell.labels.indexOf(residues[i]);if(j>=0&&!spoke(i,labels[j]))throw Error('an accidental old spoke');
       for(let j=0;j<i;j++)if(residues[j]===residues[i]&&!equalSpokes(i,j))throw Error('two distinct spokes collide');
     }
   }
   if(observe)observe({bucket,shape,spokes,vanishes});
   for(const g of bucket.gen){
     generators++;
     if(g.kind==='pair'||g.kind==='mixed'){
       if(!g.root){tangencies++;if(!isZero(pairInfo(g).H))throw Error('two distinct roots collapsed');}
       if(g.kind==='pair'&&(!spoke(g.i,labels[g.f])||!spoke(g.j,labels[g.g])))throw Error('distinct old-circle lifts collide');
       if(g.kind==='mixed'&&(!spoke(g.k,labels[g.f])||!equalSpokes(g.i,g.j)))throw Error('distinct circle/bisector lifts collide');
     }else if(g.kind==='cross'){
       if(!equalSpokes(g.i,g.j)||!equalSpokes(g.k,g.l))throw Error('distinct bisector intersection lifts collide');
     }else if(!equalSpokes(g.i,g.j)||!equalSpokes(g.j,g.k))throw Error('distinct circumcenter lifts collide');
   }
 }
 return {omittedCollinearTriples:omitted,exactTangencies:tangencies,checkedGenerators:generators,eligibleResidues:cell.all.length};
}
module.exports={field,gramBasis,exactShape,verifyFibers};
