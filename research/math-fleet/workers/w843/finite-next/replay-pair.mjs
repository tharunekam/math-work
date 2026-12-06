import { readFileSync } from "node:fs";

function verifyFull(data, lower, single = false) {
 const {cutoff,length}=data;
 const ps=[];for(let p=2;p<=cutoff;p++)if(Array.from({length:p-2},(_,i)=>i+2).every(q=>p%q))ps.push(p);
 const wanted=new Set(Array.from({length:15},(_,i)=>[0,Math.floor(i/5),i%5].join()));
 const counts={splits:0,leaves:0,arms:0,total_mass:0,least_margin:null,max_weight:0,deepest_split:0};
 function node(v,fixed){
   if(v.prime){if(!ps.includes(v.prime)||fixed.has(v.prime)||v.children.length!==v.prime)throw Error("bad split");counts.splits++;counts.arms+=v.prime;
     v.children.forEach((child,r)=>node(child,new Map([...fixed,[v.prime,r]])));return;}
   if(v.type!=='weights'||!v.sites.length||new Set(v.sites.map(a=>a[0])).size!==v.sites.length)throw Error("bad leaf");
   let total=0n,capacity=0n,max=0;
   for(const [n,w] of v.sites){if(!Number.isSafeInteger(n)||n<1||n>length||!Number.isSafeInteger(w)||w<=0||[...fixed].some(([p,r])=>n%p===r))throw Error("bad sample");total+=BigInt(w);max=Math.max(max,w);}
   for(const p of ps)if(!fixed.has(p)){const mass=Array(p).fill(0n);v.sites.forEach(([n,w])=>mass[n%p]+=BigInt(w));capacity+=mass.reduce((a,b)=>a>b?a:b);}
   if(total<=capacity)throw Error("nonpositive margin");
   const margin=Number(total-capacity);counts.leaves++;counts.total_mass+=Number(total);counts.least_margin=Math.min(counts.least_margin??margin,margin);counts.max_weight=Math.max(counts.max_weight,max);counts.deepest_split=Math.max(counts.deepest_split,fixed.size-3);
 }
 if(length%2||data.profiles.length!==(single?1:15))throw Error("bad parity normalization");
 for(const {profile,tree} of data.profiles){if(!wanted.delete(profile.join()))throw Error("duplicate profile");node(tree,new Map(profile.map((r,i)=>[ps[i],r])));}
 if(!single && wanted.size)throw Error("missing profile");
 if(lower.cutoff!==cutoff||lower.length!==length-1||JSON.stringify(lower.primes)!==JSON.stringify(ps))throw Error("bad lower target");
 const residues=lower.residues;residues.forEach((r,i)=>{if(!Number.isInteger(r)||r<0||r>=ps[i])throw Error("bad residue")});
 const mod=(a,p)=>(a%p+p)%p;
 const inv=(a,p)=>{let r=p,nr=mod(a,p),t=0n,nt=1n;while(nr){const q=r/nr;[r,nr]=[nr,r-q*nr];[t,nt]=[nt,t-q*nt];}if(r!==1n)throw Error("not coprime");return mod(t,p)};
 const primorial=ps.reduce((a,p)=>a*BigInt(p),1n);
 let origin=0n;
 for(let i=0;i<ps.length;i++){const q=BigInt(ps[i]),m=primorial/q;origin-=BigInt(residues[i])*m*inv(m,q);}
 origin=mod(origin,primorial);
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 if(gcd(origin,primorial)!==1n||gcd(origin+BigInt(length),primorial)!==1n)throw Error("bad endpoints");
 for(let n=1;n<length;n++)if(gcd(origin+BigInt(n),primorial)===1n||ps.every((p,i)=>n%p!==residues[i]))throw Error("missing gap interior");
 const old=[];for(let n=1;n<length;n++)if(ps.slice(0,-1).every((p,i)=>n%p!==residues[i]))old.push(n);
 if(single) return {cutoff,length,verified_profile:data.profiles[0].profile,complete_upper_bound:false,
    proof:counts,lower_interior_checks:length-1,consecutive_units:[origin.toString(),(origin+BigInt(length)).toString()]};
 return {cutoff,Y:length-1,uncoverable_length:length,primes:ps,residues,primorial:primorial.toString(),consecutive_units:[origin.toString(),(origin+BigInt(length)).toString()],old_survivors:old,proof:counts};
}

const [certificatePath,witnessPath,...rest] = process.argv.slice(2);
if (rest.length && !(rest.length === 1 && rest[0] === "--single-profile")) throw Error("unknown replay mode");
const certificate = JSON.parse(readFileSync(certificatePath)), witness = JSON.parse(readFileSync(witnessPath));
process.stdout.write(JSON.stringify(verifyFull(certificate,witness,rest.length === 1),null,2)+"\n");
