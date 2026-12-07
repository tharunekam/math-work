export function squareBands(catalog,minSide,maxSide,visit) {
 const bins=new Map(),str=257,lo=new Uint32Array(catalog.length),hi=new Uint32Array(catalog.length);
 const key=(a,b)=>Math.min(a,b)*str+Math.max(a,b);
 for(let i=0;i<catalog.length;i++){const [u,v,h]=catalog[i],m=BigInt("0x"+h);if(u>maxSide||v>maxSide)continue;
   if(m>>52n)throw Error("Label exceeds 52");lo[i]=Number(m&4294967295n);hi[i]=Number(m>>32n);
   const k=key(u,v);if(!bins.has(k))bins.set(k,[]);bins.get(k).push(i);}
 const stats={shapes:0,pairTrials:0,pairs:0,bandTrials:0,valid:0};
 for(let S=minSide;S<=maxSide;S+=2)for(let h=1;2*h<=S;h++) {
   function bands(height) {
     const result=[],single=bins.get(key(height,S));
     if(single)for(const i of single)result.push([lo[i],hi[i],i,-1,S]);
     for(let a=1;2*a<=S;a++){const l=bins.get(key(a,height)),r=bins.get(key(S-a,height));
       if(!l||!r)continue;stats.pairTrials+=l.length*r.length;
       for(let p=0;p<l.length;p++){const i=l[p];for(let q=2*a===S?p+1:0;q<r.length;q++){const j=r[q];
         if((lo[i]&lo[j])||(hi[i]&hi[j]))continue;
         result.push([(lo[i]|lo[j])>>>0,(hi[i]|hi[j])>>>0,i,j,a]);}}
     }
     stats.pairs+=result.length;return result;
   }
   const L=bands(h);if(!L.length)continue;const R=2*h===S?L:bands(S-h);if(!R.length)continue;stats.shapes++;
   stats.bandTrials+=L.length*R.length;
   for(let i=0;i<L.length;i++){const l=L[i];for(let j=L===R?i+1:0;j<R.length;j++){
     const r=R[j];if((l[0]&r[0])||(l[1]&r[1]))continue;const m=BigInt((l[0]|r[0])>>>0)|(BigInt((l[1]|r[1])>>>0)<<32n);
     stats.valid++;visit(m,S,h,l[4],r[4],l[2],l[3],r[2],r[3]);}}
 }
 return stats;
}
