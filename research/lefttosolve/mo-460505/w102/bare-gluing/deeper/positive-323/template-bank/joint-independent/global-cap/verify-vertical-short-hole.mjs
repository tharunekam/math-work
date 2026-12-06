// The 27-point triangle-hull condition forbids any closed nine-point subsystem.
export function verticalHoleAudit(original,oldMask,sha256) {
 const N=2187,has=(a,d,t)=>!!(a[(d*N+t)>>3]&(1<<((d*N+t)&7))),put=(a,d,t)=>{a[(d*N+t)>>3]|=1<<((d*N+t)&7);};
 const neg=x=>{let y=0;for(let p=1;p<N;p*=3)y+=p*((3-Math.floor(x/p)%3)%3);return y;};
 const rep=x=>Math.min(x,neg(x));
 const add=(x,y)=>{let a=0;for(let p=1;p<N;p*=3)a+=p*((Math.floor(x/p)+Math.floor(y/p))%3);return a;};
 const since=new Uint8Array(oldMask.length),families=[],implicit=[],prior=[],all=new Set(),zeros=Array.from({length:2187},(_,d)=>original[d]===0);
 if(!zeros[1]||!zeros[2])throw Error('The physical vertical is not short.');
 // Enumerate horizontal projective points, independently of signed axis enumeration.
 for(let u=1;u<729;u++){const negH=Math.floor(neg(3*u)/3);if(u>negH)continue;
   const dirs=[rep(3*u),rep(3*u+1),rep(3*u+2)].sort((a,b)=>a-b);
   for(const t of [1,2]){const d=dirs[0],signed=[d,rep(add(d,t)),rep(add(d,neg(t)))].sort((a,b)=>a-b);
     if(JSON.stringify(signed)!==JSON.stringify(dirs)||new Set(dirs).size!==3)throw Error('Coset and line orbit differ.');
     const code=d*N+t;if(all.has(code))throw Error('Duplicated family');all.add(code);
     const hits=dirs.filter(a=>has(oldMask,a,t)).length;if(hits!==0&&hits!==3)throw Error('Prior partial family.');
     if(hits===3){prior.push([d,t]);continue;}
     if(dirs.some(a=>original[a]>=0)){implicit.push([d,t]);continue;}
     families.push([d,t]);for(const a of dirs)put(since,a,t);
   }
 }
 // The signed gluing edge indexed 1005 has antecedent D(141)=1135, consequent D(774)=1.
 if(!families.some(([d,t])=>d===774&&t===1))throw Error('Missing vertical target.');
 const extra=[141,rep(add(141,1135)),rep(add(141,neg(1135)))].sort((a,b)=>a-b);
 if(JSON.stringify(extra)!=='[141,1033,1084]')throw Error('Incorrect chained signed orbit.');
 for(const d of extra){if(original[d]>=0||has(oldMask,d,1135)||has(since,d,1135))throw Error('Previously excluded chained family');put(since,d,1135);}
 const combined=oldMask.map((v,i)=>v|since[i]);
 return {projective_vertical_families:all.size,already_recorded:prior.length,conflicting_with_an_original_row:implicit.length,
   previously_unassigned_families:families,additional_chained:[141,1135],signed_delta:3*(families.length+1),
   direct_signed_targets:families.length*3,vertical_target:[774,1],delta_sha256:sha256(since),combined_sha256:sha256(combined),delta:since,combined};
}
