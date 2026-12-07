'use strict';
function nearScreen(Ashapes,Bshapes,q,r,na,nb,low,high,orientations=[1,-1],respectReflection=false,exchangeReflection=false){
 const budget=2*(q+r)-1-na-nb;
 if(budget<0||budget>6)throw Error('unsupported deficit');
 const stats={arrangements:0,disjoint:0,withRot:0,withBoth:0,compatible:0,maxTrace:0,maxProductTrace:0,gcd:0,examples:[]};
 let mat=[],lut=new Map(),H=[],invs=[];
 function put(a,b,c,d){
   if(a<0||!a&&(b<0||!b&&(c<0||!c&&d<0))){a=-a;b=-b;c=-c;d=-d;}
   const h=Math.max(Math.abs(a),Math.abs(b),Math.abs(c),Math.abs(d));
   const k=h<1024?(((a+1024)*2048+b+1024)*2048+c+1024)*2048+d+1024:[a,b,c,d].join(',');let id=lut.get(k);if(id!==undefined)return id;
   if(h>=33554432)throw Error('matrix precision');id=mat.length;mat.push([a,b,c,d]);H.push(h);lut.set(k,id);return id;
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
   const nearA=new Set();for(const a of A)for(const w of words)nearA.add(mul(a,w));
   for(const B0 of Bshapes)for(const delta of orientations){
     const B=B0.map(([a,b,c,d])=>put(a,delta*b,delta*c,d)),NB=N(B),rel=new Set();
     const inverses=B.map(inv),overlaps=new Set();for(const x of nearA)for(const v of inverses)rel.add(mul(x,v));
     for(const x of NA)for(const y of NB)overlaps.add(mul(x,inv(y)));
     let leftFix=[],rightFix=[];
     if(exchangeReflection){
       if(respectReflection||A.length!==B.length||!A.every(x=>B.includes(reflect(x))))throw Error('an exchanged member must be the reflected chart');
       function stabilizer(X){const a0=inv(X[0]);return X.map(y=>mul(y,a0)).filter(h=>X.every(x=>X.some(y=>canEqual(mul(h,x),y))));}
       leftFix=stabilizer(A);rightFix=stabilizer(B);
     }
     const bs=new Set(B),rb=B.map(reflect),local=respectReflection?B.map(x=>mul(x,inv(rb[0]))).filter(h=>rb.every(y=>bs.has(mul(h,y)))):[];
     if(respectReflection&&!local.length)throw Error('missing smaller reflection');
     if(NA.length!==na||NB.length!==nb)throw Error('shape size');
     stats.arrangements+=rel.size;
     for(const g of rel){
       if(overlaps.has(g))continue;stats.disjoint++;
       if(respectReflection){const mirror=reflect(g);if(!sym.some(h=>local.some(k=>canEqual(mul(h,mirror),mul(g,k)))))continue;}
       if(exchangeReflection){
         const inverseMirror=inv(reflect(g));
         if(!rightFix.some(j=>leftFix.some(k=>canEqual(mul(g,j),mul(k,inverseMirror)))))continue;
         stats.exchangeEligible=(stats.exchangeEligible||0)+1;
       }
       const Bplaced=B.map(x=>mul(g,x));
       if(respectReflection){if(!sym.some(h=>Bplaced.every(x=>{const y=mul(h,reflect(x));return Bplaced.some(v=>canEqual(y,v));})))continue;
         stats.reflectionFixed=(stats.reflectionFixed||0)+1;}
       const X=A.concat(Bplaced),Y=NA.concat(NB.map(x=>mul(g,x))),targets=new Set(Y);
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
       if(!trans.length)continue;
       const joint=require('./simultaneous-integral-marks.cjs').simultaneousMarks(A.map(i=>mat[i]),X.map(i=>mat[i]),Y.map(i=>mat[i]),budget);
       stats.looseBoth=(stats.looseBoth||0)+1;if(!joint.survivors.length)continue;stats.withBoth++;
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

module.exports={nearScreen};
