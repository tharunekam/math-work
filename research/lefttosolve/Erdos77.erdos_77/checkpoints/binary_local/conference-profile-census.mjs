function conferenceProfiles(maxSmall=6) {
 const tally={labeled_graphs:0,ordered_pairs:0,core_threshold_tests:0,paley:[]};
 function check(a,label) {
  const n=a.length,deg=a.map(row=>row.reduce((s,x)=>s+Number(x),0));
  const t=deg.map(d=>2*d-(n-1));const energy=t.reduce((s,x)=>s+x*x,0);
  const terms=[];let B=0;
  for(let x=0;x<n;x++) for(let y=0;y<n;y++) if(x!==y) {
   const sigma=a[x][y]?1:-1;let common=0,d=0;
   for(let z=0;z<n;z++) if(z!==x&&z!==y) {d+=a[x][z]!==a[y][z]?1:0;common+=sigma===1?(a[x][z]&&a[y][z]?1:0):(!a[x][z]&&!a[y][z]?1:0);}
   B=Math.max(B,common+1);terms.push([x,y,sigma,common,d]);
  }
  let deficit=0,lo=Infinity,hi=-Infinity;
  for(const [x,y,sign,c,d] of terms) {const loss=B-1-c;deficit+=loss;
   if(2*d!==2*(n-1-2*B)+sign*(t[x]+t[y])+4*loss)throw Error("signed distance");
   lo=Math.min(lo,d);hi=Math.max(hi,d);}
  if(4*deficit+3*energy!==n*(n-1)*(4*B+1-n))throw Error("conference budget");
  for(let L=0;L<n;L++){
   const bad=t.filter(v=>Math.abs(v)>L).length;
   if(bad*(L+1)**2>energy)throw Error("bad energy core");
   for(const [x,y,,,d] of terms)if(Math.abs(t[x])<=L&&Math.abs(t[y])<=L&&n-1>d+2*B+L)throw Error("core separation");
   tally.core_threshold_tests++;
  }
  tally.ordered_pairs+=terms.length;
  if(label)tally.paley.push({family:label,n,B,energy,deficit,min_distance:lo,max_distance:hi});
 }
 for(let n=0;n<=maxSmall;n++)for(let z=0;z<2**(n*(n-1)/2);z++) {
  const a=Array.from({length:n},()=>Array(n).fill(false));
  for(let i=0;i<n;i++)for(let j=0;j<i;j++)if(z>>(i*(i-1)/2+j)&1)a[i][j]=a[j][i]=true;
  check(a,null);tally.labeled_graphs++;
 }
 for(const q of [5,13,17,29,37,41,53]) {
  const squares=new Set();for(let z=1;z<q;z++)squares.add(z*z%q);
  const a=Array.from({length:q},(_,i)=>Array.from({length:q},(_,j)=>i!==j&&squares.has((q+i-j)%q)));
  check(a,'Paley('+q+')');check(a.slice(0,-1).map(row=>row.slice(0,-1)),'Paley('+q+')-v');
 }
 return tally;
}
console.log(JSON.stringify(conferenceProfiles(6),null,2));
