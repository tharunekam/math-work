"use strict";
const fs=require("node:fs");
function readWitness(path){
 const q=JSON.parse(fs.readFileSync(path,"utf8")),T=10080,sg=[1,1,-1,1,-1,1,-1,-1];
 if(q.period!==T||q.geometric_ratios_weights_2_to_9.join(",")!==sg.join(","))throw Error("wrong cofactor");
 const decode={a:-2,b:-1,"0":0,c:1,d:2},p=Array.from(q.product_numerator,x=>decode[x]);
 if(p.length!==T-44||p.some(v=>!Number.isInteger(v)))throw Error("invalid product numerator");
 let r=p.slice();for(let w=2;w<=9;w++){const next=Array(r.length+w).fill(0);for(let i=0;i<r.length;i++){next[i]+=r[i];next[i+w]-=sg[w-2]*r[i];}r=next;}
 const first=r.map(v=>v===1?"+":v===-1?"-":"?").join("");
 if(first!==q.first_row_period||first.length!==T||first.includes("?")||first[0]!=="+")throw Error("unverified raw block");
 const counts=Array(5).fill(0);for(let i=0;i<T;i++)counts[(p[i]||0)+2]++;if(counts.join(",")!=="110,2488,5002,2372,108")throw Error("wrong witness");
 return p;
}

function multiplyBinary(a,b) {
 const c=new Uint8Array(a.length+b.length-1);
 for(let i=0;i<a.length;i++)if(a[i])for(let j=0;j<b.length;j++)c[i+j]^=b[j];
 return c;
}
function stateColumns(p) {
 const T=p.length;
 return Array.from({length:T},(_,n)=>{
   let c=0n;for(let j=0;j<45;j++)if(p[(n-j+T)%T])c|=1n<<BigInt(j);
   return c;
 });
}
function linearBasis(indices,columns) {
 const pivots=Array(45),selected=[];
 for(let n of indices){
   let x=columns[n];
   for(let b=44;b>=0;b--)if((x>>BigInt(b))&1n){
     if(pivots[b])x^=pivots[b];
     else{pivots[b]=x;selected.push(n);break;}
   }
 }
 return selected;
}
function localChecks(p,columns,defects) {
 const positions=new Set(defects),basis=Array(45).fill(null),intervals=[];let lo=0;
 for(let i=0;i<p.length;i++){
   if(p[i])continue;
   let c=columns[i],bit=Number(positions.has(i)),relation=new Set([i]);
   for(let b=44;b>=0;b--)if(c>>BigInt(b)&1n){
     const row=basis[b];
     if(!row){basis[b]=[c,bit,relation];c=-1n;break;}
     c^=row[0];bit^=row[1];
     for(let j of row[2]){if(relation.has(j))relation.delete(j);else relation.add(j);}
   }
   if(c===0n&&bit===1){
     let s=0n,z=0;for(let j of relation){if(j<lo||j>i||p[j])throw Error("local position");s^=columns[j];z^=Number(positions.has(j));}
     if(s||!z)throw Error("local check");
     intervals.push([lo,i]);lo=i+1;basis.fill(null);
   }
 }
 return intervals;
}
function verifiedBasis(T,denominator) {
 // Exponents of the 44 independent sign functions used by the decoder.
 const functions=[];
 for(let i=0;i<16;i++)functions.push(n=>n%16===i);
 for(let i=0;i<4;i++)functions.push(n=>n%32>=16&&n%4===i);
 for(let i=0;i<4;i++)for(let q=0;q<2;q++)functions.push(n=>n%4===i&&(n%3===q||n%3===2));
 for(let m of [5,7])for(let j=0;j<m-1;j++)functions.push(n=>n%m===j||n%m===m-1);
 for(let r=0;r<3;r++)for(let q=0;q<2;q++)functions.push(n=>n%9===r+3*q||n%9===r+6);
 const cols=[];
 for(let f of functions){
   const word=Uint8Array.from({length:T},(_,n)=>Number(f(n)));
   for(let n=0;n<T;n++){let x=0;for(let j=0;j<denominator.length;j++)if(denominator[j])x^=word[(n-j+T)%T];if(x)throw Error("basis recurrence");}
   let v=0n;for(let j=0;j<44;j++)if(word[j])v|=1n<<BigInt(j);cols.push(v);
 }
 if(functions.length!==44||linearBasis(cols.map((_,i)=>i),cols).length!==44)throw Error("basis rank");
}
function evenSigns(k) {
 const out=[];
 for(let mask=0;mask<1<<k;mask++){
   const signs=Array.from({length:k},(_,i)=>mask>>i&1?-1:1);
   if(signs.reduce((a,b)=>a*b,1)===1)out.push(signs);
 }
 return out;
}
function bestTwo(P,T) {
 const y=Int8Array.from({length:T},(_,n)=>P[n]%2?0: Math.abs(P[n]||0)===2?-1:1);
 const triples=evenSigns(3),fives=evenSigns(5),sevens=evenSigns(7),nines=[];
 for(let a of triples)for(let b of triples)for(let c of triples)nines.push([a[0],b[0],c[0],a[1],b[1],c[1],a[2],b[2],c[2]]);
 const best=[-1e6,-1e6];
 function offer(z,v){if(v>z[0]){z[1]=z[0];z[0]=v;}else if(v<z[0]&&v>z[1])z[1]=v;}
 let outer=0;
 for(let five of fives)for(let seven of sevens){
   const grid=new Int16Array(32*9);
   for(let n=0;n<T;n++)grid[(n%32)*9+n%9]+=y[n]*five[n%5]*seven[n%7];
   for(let nine of nines){
     outer++;
     const terms=new Int16Array(32*3);
     for(let i=0;i<32;i++)for(let k=0;k<9;k++)terms[3*i+k%3]+=grid[9*i+k]*nine[k];
     const local=[];
     for(let r=0;r<4;r++){
       const top=[-1e6,-1e6];
       for(let pattern of triples)for(let u of [-1,1]){
         const score=[0,0,0,0];
         for(let j=0;j<4;j++){const i=r+4*j;for(let k=0;k<3;k++)score[j]+=pattern[k]*(terms[3*i+k]+u*terms[3*(i+16)+k]);}
         for(let mask=0;mask<16;mask++){
           let value=0;for(let j=0;j<4;j++)value+=(mask>>j&1?-1:1)*score[j];offer(top,value);
         }
       }local.push(top);
     }
     const max=local.reduce((t,z)=>t+z[0],0);offer(best,max);
     for(let z of local)if(z[1]>-1e6)offer(best,max-z[0]+z[1]);
   }
 }
 return {outer,correlations:best,distances:best.map(v=>(y.reduce((a,b)=>a+Math.abs(b),0)-v)/2)};
}
function longestHomogeneous(data){
 const {T,p,v,def}=data,marked=new Set(def);let max=-1,starts=[],ends=[];
 for(let off=0;off<T;off++){let piv=new Array(45),rhs=new Int8Array(45),length=0;
 for(let k=0;k<T;k++){let n=(off+k)%T;if(!p[n]){
 let x=v[n],b=+marked.has(n);
 for(let j=44;j>=0;j--)if(x>>BigInt(j)&1n){if(piv[j]){x^=piv[j];b^=rhs[j];}else{piv[j]=x;rhs[j]=b;x=-1n;break;}}
 if(x===0n&&b)break;}length++;}
 if(length>max){max=length;starts=[];}if(length===max)starts.push(off);ends.push(off+length);}
 return{max,starts,ends};}
function run(witness,certificate){
 const P=readWitness(witness),T=10080,p=Uint8Array.from({length:T},(_,n)=>(P[n]||0)&1),D8=Array.from({length:8},(_,i)=>i+2).reduce((d,w)=>{const b=new Uint8Array(w+1);b[0]=b[w]=1;return multiplyBinary(d,b);},[1]);
 const D9=multiplyBinary(D8,[1,1]),z=multiplyBinary(p,D9);for(let i=0;i<z.length;i++)if(z[i]!==Number(i===0||i===T))throw Error("ordinary parity identity");
 const columns=stateColumns(p),even=[],defect=[],used=new Set;
 for(let n=0;n<T;n++)if(!p[n]){even.push(n);if(P[n])defect.push(n);}
 const marked=new Set(defect),checks=JSON.parse(fs.readFileSync(certificate,"utf8"));
 if(checks.length!==defect.length)throw Error("count");
 for(let c of checks){
   if(c.length!==4)throw Error("not four sites");let sum=0n,count=0;
   for(let n of c){if(!Number.isInteger(n)||n<0||n>=T||p[n]||used.has(n))throw Error("non-disjoint site");used.add(n);sum^=columns[n];count+=Number(marked.has(n));}
   if(sum||count!==1)throw Error("invalid dual check");
 }
 let remaining=even.filter(n=>!used.has(n)),bases=0;
 const rank=linearBasis(even,columns).length;while(remaining.length>=rank){let q=linearBasis(remaining,columns);if(q.length!==rank)break;bases++;let u=new Set(q);remaining=remaining.filter(n=>!u.has(n));}
 verifiedBasis(T,D8);
 const decoded=bestTwo(P,T),toggled=[1,3,4,5,8,9,10,14,16,20,21,22,25,26,27,29];
 let impulse=new Uint8Array(30);for(let i of toggled)impulse[i]=1;
 const divisor=new Uint8Array(17);divisor[0]=divisor[16]=1;
 const test=multiplyBinary(impulse,divisor);for(let i=0;i<test.length;i++)if(test[i]!==Number(D8[i-1]||0))throw Error("explicit edit identity");
 const second=even.filter(n=>marked.has(n)!==(n%16===1)).length;
 if(decoded.distances[0]!==218||decoded.distances[1]!==second||second!==489)throw Error("decoded extremum");
 const stretch=longestHomogeneous({T,p,v:columns,def:defect});
 const phase=1693,packed=[];let boundary=phase;
 while(boundary<phase+T){const end=T*Math.floor(boundary/T)+stretch.ends[boundary%T];packed.push([boundary,end]);boundary=end+1;}
 if(stretch.max!==147||packed.length!==114||boundary!==phase+T)throw Error("packing replay");
 return {period:T,longest_locally_consistent:stretch.max,maximizing_phases:stretch.starts,packing_phase:phase,packing_intervals:packed,even_sites:even.length,defect_sites:defect.length,disjoint_four_site_checks:checks.length,even_column_rank:rank,unused_disjoint_information_sets:bases,remaining_even_sites:remaining.length,local_intervals:localChecks(p,columns,defect),decoder:decoded,second_pattern_first_row_edits:toggled};
}
if(require.main===module)console.log(JSON.stringify(run(process.argv[2],process.argv[3]),null,2));
