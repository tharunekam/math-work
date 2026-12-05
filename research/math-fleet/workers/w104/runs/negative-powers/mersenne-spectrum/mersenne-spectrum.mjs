function primitive(m){
 const q=2**m,M=q-1,E=new Int32Array(M),L=new Int32Array(q);
 for(let k=3;k<q;k+=2){
   let x=1,j=0;do{E[j]=x;L[x]=j;let y=x*2;x=y>=q?y^(q+k):y;j++}while(j<M&&x!==1);
   if(j===M&&x===1)return {q,M,E,L,mod:q+k};
 }
 throw Error("no primitive modulus");
}
function gcd(a,b){while(b){let t=a%b;a=b;b=t}return a}
function census(m,r,f){
 const {q,M,E,L,mod}=f,D=2**r;const e=(q-D)%M,plus=(2*D-1)%M;
 let p=new Int32Array(q),raw=[],hists=[];
 for(let exp of [e,plus]){
   let bins=new Uint32Array(q);
   for(let x=1;x<q;x++)p[x]=E[(L[x]*exp)%M];
   for(let x=0;x<q;x+=2)bins[p[x]^p[x+1]]+=2;
   let hi=0,generic=0,at=-1;const spectrum={};
   for(let b=0;b<q;b++){
     const n=bins[b];spectrum[n]=(spectrum[n]||0)+1;hi=Math.max(hi,n);
     if(b>1&&n>generic){generic=n;at=b}
   }
   raw.push([hi,generic,at,bins[0],bins[1]]);hists.push(spectrum);
   if(exp===e&&bins[1]!==2**gcd(m,r+1))throw Error("wrong special fibre");
 }
 // Pair of restricted spectra, for a genuine positive Mersenne exponent with r+1<m.
 if(r+1<m){
   let a={...hists[0]},b={...hists[1]};
   for(let j=3;j<=4;j++){a[raw[0][j]]--;b[raw[1][j]]--}
   for(let key of new Set([...Object.keys(a),...Object.keys(b)]))if((a[key]||0)!==(b[key]||0))throw Error("reflection");
 }
 return {m,r,mod,negative:raw[0],positive:raw[1],negative_spectrum:hists[0],positive_spectrum:hists[1]};
}
function run(upto){let rows=[];for(let m=3;m<=upto;m++){let f=primitive(m);for(let r=1;r<=Math.min(m-2,12);r++)rows.push(census(m,r,f))}return rows}
const result=run(Number(process.argv[2]||20));console.log(JSON.stringify(result));
