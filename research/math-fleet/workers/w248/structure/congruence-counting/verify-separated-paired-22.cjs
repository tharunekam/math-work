'use strict';
const {enumerateCandidates}=require('./verify-terminal-through-32.cjs');
const {fixedProfile}=require('./compact-terminal-profile.cjs');
function nearScreen(Ashapes,Bshapes,q,r,na,nb,low,high,orientations=[1,-1],respectReflection=false){
 const budget=2*(q+r)-1-na-nb;
 if(budget<0||budget>3)throw Error('unsupported deficit');
 const stats={arrangements:0,disjoint:0,withRot:0,withBoth:0,compatible:0,maxTrace:0,maxProductTrace:0,gcd:0,examples:[]};
 let mat=[],lut=new Map(),H=[],invs=[];
 function put(a,b,c,d){
   if(a<0||!a&&(b<0||!b&&(c<0||!c&&d<0))){a=-a;b=-b;c=-c;d=-d;}
   let k=[a,b,c,d].join(','),id=lut.get(k);if(id!==undefined)return id;
   const h=Math.max(Math.abs(a),Math.abs(b),Math.abs(c),Math.abs(d));if(h>=33554432)throw Error('matrix precision');id=mat.length;mat.push([a,b,c,d]);H.push(h);lut.set(k,id);return id;
 }
 function mul(i,j){const[a,b,c,d]=mat[i],[e,f,g,h]=mat[j];return put(a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h);}
 function inv(i){const[a,b,c,d]=mat[i];return invs[i]??(invs[i]=put(d,-b,-c,a));}
 const S=put(0,-1,1,0),T=put(1,1,0,1),V=put(1,-1,0,1),I=put(1,0,0,1),marks=[S,T,V],nbh=i=>[i,...marks.map(h=>mul(i,h))];
 const N=A=>[...new Set(A.flatMap(nbh))],tr=i=>Math.abs(mat[i][0]+mat[i][3]);
 let used=new Set([I]),wave=[I],words=[];for(let d=1;d<=high;d++){let n=[];for(const x of wave)for(const t of marks){let v=mul(x,t);if(!used.has(v)){used.add(v);n.push(v);}}wave=n;if(d>=low)words.push(...wave);}
 const gcd=(a,b)=>{while(b){const t=a%b;a=b;b=t;}return Math.abs(a);};
 function canEqual(a,b){
   if(a===b)return true;if(H[a]+H[b]<1025)return false;stats.gcd++;
   for(const sign of [-1,1]){let g=0;for(let j=0;j<4;j++){g=gcd(g,Math.abs(mat[a][j]-sign*mat[b][j]));if(g&&g<1025)break;}if(!g||g>=1025)return true;}
   return false;
 }
 for(const A0 of Ashapes){
   const A=A0.map(x=>put(...x)),NA=N(A),anchors=A.slice(0,budget+1).map(inv);
   const reflect=i=>{const [a,b,c,d]=mat[i];return put(a,-b,-c,d);};
   const AR=A.map(reflect),aset=new Set(A);
   const sym=respectReflection?A.map(x=>mul(x,inv(AR[0]))).filter(t=>AR.every(x=>aset.has(mul(t,x)))):[];
   if(respectReflection&&!sym.length)throw Error('missing symmetry of larger shape');
   for(const B0 of Bshapes)for(const delta of orientations){
     const B=B0.map(([a,b,c,d])=>put(a,delta*b,delta*c,d)),NB=N(B),rel=new Set();
     for(const a of A)for(const w of words){const aw=mul(a,w);for(const b of B)rel.add(mul(aw,inv(b)));}
     if(NA.length!==na||NB.length!==nb)throw Error('shape size');
     stats.arrangements+=rel.size;
     for(const g of rel){
       const X=A.concat(B.map(x=>mul(g,x))),Y=NA.concat(NB.map(x=>mul(g,x))),targets=new Set(Y);
       if(targets.size!==na+nb)continue;stats.disjoint++;
       const Bplaced=X.slice(A.length);
       if(respectReflection){
         if(!sym.some(h=>Bplaced.every(x=>{const y=mul(h,reflect(x));return Bplaced.some(v=>canEqual(y,v));})))continue;
         stats.reflectionFixed=(stats.reflectionFixed||0)+1;
       }
       let maxY=0;for(const y of Y)maxY=Math.max(maxY,H[y]);
       const candidates=new Set(Y.flatMap(y=>anchors.map(a=>mul(y,a))));
       function coverage(h){
         const exterior=[];
         for(const x of X){
           const v=mul(h,x);
           if(targets.has(v)||H[v]+maxY>=1025&&Y.some(y=>canEqual(v,y)))continue;
           exterior.push(v);if(exterior.length>budget)return null;
         }
         return exterior;
       }
       const rot=[],trans=[];
       for(const h of candidates){const k=tr(h);stats.maxTrace=Math.max(stats.maxTrace,k);if(k!==0&&k<1025)continue;
         const outside=coverage(h);if(outside)rot.push([h,outside]);}
       if(!rot.length)continue;stats.withRot++;
       for(const h of candidates){const k=tr(h);if(h===I||k!==2&&k+2<1025)continue;
         const outside=coverage(h);if(outside)trans.push([h,outside]);}
       if(!trans.length)continue;stats.withBoth++;
       for(const [u,e]of rot)for(const [v,f]of trans){
         const trace=tr(mul(u,v));stats.maxProductTrace=Math.max(stats.maxProductTrace,trace);
         if(trace!==1&&trace+1<1025)continue;
         if(budget<=1&&e.length&&f.length&&!canEqual(e[0],f[0]))continue;
         stats.compatible++;if(stats.examples.length<3)stats.examples.push({A:A0,B:B0,g:mat[g],u:mat[u],v:mat[v]});
       }
     }
   }
 }
 return stats;
}
function embeds(A,B,N0=1025){const canon=a=>a.find(x=>x)<0?a.map(t=>-t):a,mul=(a,b)=>canon([a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3]]),iv=a=>canon([a[3],-a[1],-a[2],a[0]]),M=[[1,0,0,1],[0,1,-1,0],[1,1,0,1],[1,-1,0,1]],gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),ref=a=>canon([a[0],-a[1],-a[2],a[3]]);let fits=0,checked=0;for(let a of A)for(let b0 of B)for(let b of [b0,b0.map(ref)]){let N=Array.from(new Map(b.flatMap(v=>M.map(t=>{let z=mul(v,t);return [z.join(),z]}))).values());let fit=N.some(z=>{let h=mul(z,iv(a[0]));return a.every(v=>{let w=mul(h,v);return N.some(y=>[-1,1].some(s=>{let g=0;for(let j=0;j<4;j++)g=gcd(g,Math.abs(w[j]-s*y[j]));return g===0||g>=N0;}));});});if(fit)fits++;checked++;}return {fits,checked};}

const cases=[[13,25,9,18,3,4],[14,27,8,16,3,4],[16,30,6,12,3,6],[16,30,6,13,3,4],[16,31,6,12,3,4],[17,32,5,11,3,4],[21,39,1,4,3,4]];
function verify(){
 const profile=fixedProfile(3,22,0).profile.map(r=>r[0]/2),parts=[];
 function visit(rem,cap,list,pay){if(rem===0){if(list.length>1&&pay<44)parts.push([list,pay]);return;}
   for(let v=1;v<=Math.min(rem,cap);v++)visit(rem-v,v,[...list,v],pay+profile[v]);}
 visit(22,22,[],0);
 const shapes=new Map();
 function get(k,n){let key=k+','+n;if(!shapes.has(key))shapes.set(key,enumerateCandidates(k,false,{slack:n-2*k+1,closedMin:n,closedMax:n,shapesOnly:true}).owned);return shapes.get(key);}
 const rows=cases.map(([q,a,r,b,lo,hi])=>{
   const A=get(q,a),B=get(r,b);const out=nearScreen(A,B,q,r,a,b,lo,hi);
   if(out.compatible||out.withBoth||!out.disjoint)throw Error('unresolved near configuration');
   const far=q<=b+1?embeds(A,B):{fits:0,checked:0};if(far.fits)throw Error('possible far embedding');
   return {q,a,r,b,lo,hi,large:A.length,small:B.length,far,...out};
 });return {parts,rows};
}
if(require.main===module)console.log(JSON.stringify(verify()));
module.exports={nearScreen,verify};
