import { readFileSync } from "node:fs";
import { join } from "node:path";
import { createHash } from "node:crypto";
const hash = s => createHash("sha256").update(s).digest("hex");
function independentUniversal(fx) {
 const step=278460,minN=2241206;
 function proves(mod,u,w){const [q,r,s,t]=w.map(BigInt),M=BigInt(mod),U=BigInt(u);return r>0n&&s>0n&&t>0n&&5n*r*s*t===q+1n&&q>108n&&108n*5n*s*s*t<=(q-108n)*BigInt(minN)&&(r*(278460n*U+1n)+s)%q===0n&&(r*278460n*M)%q===0n}
 let substitutions=0,congruences=0;
 for(const mask of fx.masks){
   const allowed=BigInt(mask.old),keep=BigInt(mask.mask);if((allowed&keep)!==keep)throw Error("mask weakening");
   for(let i=0;i<mask.m;i++){
     const rem=(step*i+1)%mask.m;
     if(!Number(allowed>>BigInt(rem)&1n)||Number(keep>>BigInt(rem)&1n))continue;
     if(!mask.terms.some(term=>term[0]===i&&term[1]===rem&&proves(mask.m,i,term.slice(2))))throw Error("missing mask residue "+[mask.m,i]);
     substitutions++;
   }
 }
 const groups=fx.groups.map(({m,rows})=>{const owner=Array(m);for(const [u,w] of rows){if(owner[u]||!(0<=u&&u<m)||!proves(m,u,w))throw Error("bad conductor");owner[u]=w;congruences++}return {m,owner}});
 return {groups,substitutions,congruences};
}
function independentlyReversedScan(fixture,lowN,highN,groupRows) {
 const C=278460,low=lowN===0n?0:Number((lowN-1n)/278460n),high=Number((highN-1n)/278460n);
 const masks=fixture.masks.map(t=>({q:t.m,allow:Array.from({length:t.m},(_,n)=>((BigInt(t.mask)>>BigInt(n))&1n)===1n)}));
 const wheel=[41,47,29,19,43,23];
 function inverse(a,m){for(let j=1;j<m;j++)if(a*j%m===1)return j;throw Error("nonprime wheel")}
 let residues=[0],H=1;
 for(const q of wheel){const allowed=masks.find(x=>x.q===q).allow;
   // Invert each legal n class by CRT directly rather than trying every k-lift.
   let diff=inverse((C%q)*(H%q)%q,q),next=[];
   for(let n=0;n<q;n++)if(allowed[n])for(const a of residues){
      const origin=(1+(C%q)*(a%q))%q;
      next.push(a+H*((n-origin+q)*diff%q));
   }residues=next;H*=q;
 }
 const lowBand=Math.floor(low/H),width=Math.floor(high/H)-lowBand+1;
 const keepAll=(1n<<BigInt(width))-1n;
 const rest=masks.filter(o=>!wheel.includes(o.q)).map(o=>{const q=o.q,L=q*Math.ceil(width/q),step=(C%q)*(H%q)%q,ones=((1n<<BigInt(L))-1n)/((1n<<BigInt(q))-1n);
  const row=Array.from({length:q},(_,n)=>{let b=0n;for(let t=0;t<q;t++)b=(b<<1n)+(o.allow[(n+step*t)%q]?1n:0n);
    return (b*ones)>>BigInt(L-width)});
  return {q,first:(1+step*(lowBand%q))%q,row,count:o.allow.filter(Boolean).length}
 });
 rest.sort((a,b)=>a.count*b.q-b.count*a.q);
 let hits=0,selected=0,remaining=[];
 for(const r of residues){let bits=keepAll;for(const a of rest){const first=(a.first+(C%a.q)*(r%a.q))%a.q;bits&=a.row[first];if(bits===0n)break}
   if(bits===0n)continue;
   const hex=bits.toString(16);
   for(let col=0;col<hex.length;col++){
     const code=hex.charCodeAt(col),mask=code>96?code-87:code-48;if(mask===0)continue;
     for(let bit=0;bit<4;bit++){if(!(mask&(1<<bit)))continue;
       const lane=width-1-(hex.length-col-1)*4-bit,k=r+H*(lowBand+lane);
       if(k<=low||k>high)continue;
       hits++;
       let witness;
       for(const g of groupRows){witness=g.owner[k%g.m];if(witness)break}
       if(witness){const [q,a,b,t]=witness;if((a*((C*(k%q)+1)%q)+b)%q!==0||5*a*b*t!==q+1)throw Error("false individual group");
         selected++;
       }else remaining.push(k);
     }
   }
 }
 remaining.sort((a,b)=>a-b);
 return {hits,selected,remaining};
}
const [root,fixturePath,registeredParent]=process.argv.slice(2);
const parent=readFileSync(registeredParent,"utf8");if(hash(parent)!=="fd62145056269decdeaa02dfdceaf705981980aa10e56d6e5701c68008d02544")throw Error("unexpected registered parent");
const source=parent.slice(parent.lastIndexOf("def H2 : Prop :=")).match(/\(\[\(11,1594\)(.*?)\] : List \(ℕ × ℕ\)\)/s)[0],original=[...source.matchAll(/\((\d+),(\d+)\)/g)].map(z=>[Number(z[1]),z[2]]);
const fixture=JSON.parse(readFileSync(fixturePath,"utf8"));if(JSON.stringify(original)!==JSON.stringify(fixture.masks.map(z=>[z.m,z.old])))throw Error("mask mismatch");
const rec=JSON.parse(readFileSync(join(root,"coverage-1e20.json"),"utf8")),verified=independentUniversal(fixture),out=[];let total=0,selected=0,hard=0;
for(let fileIndex=9;fileIndex>=0;fileIndex--){const item=rec.sha256Files[fileIndex],text=readFileSync(join(root,item.file),"utf8");if(hash(text)!==item.sha256)throw Error("bad "+item.file);const entries=text.trim().split("\n").map(JSON.parse);
 for(let i=fileIndex*10+9;i>=fileIndex*10;i--){const low=BigInt(i)*10n**18n,top=low+10n**18n,z=independentlyReversedScan(fixture,low,top,verified.groups),expected=rec.blocks[i];const rows=entries.filter(([k])=>{const p=278460n*BigInt(k)+1n;return low<p&&p<=top});
 if(z.hits!==expected.starts||z.selected!==expected.groupHits||z.remaining.length!==rows.length||rows.some(([k],j)=>k!==z.remaining[j]))throw Error("incorrect position set in interval "+i);
 for(const [k,r,s,t] of rows){const [K,R,S,T]=[k,r,s,t].map(BigInt),p=278460n*K+1n,q=5n*R*S*T-1n;if(R<=0n||S<=0n||T<=0n||q<=108n||(R*p+S)%q!==0n)throw Error("bad witness coefficients");const b=(R*p+S)/q,x=S*T*b,d=5n*x-p;if(d<=0n||p<108n*d||3n*x>p||x%S||x%b||(S+b)%d||d*q!==p+5n*S*S*T)throw Error("incorrect direct denominators");}
 out.push([i,z.hits,z.selected,rows.length,hash(z.remaining.join("\n")+"\n")]);total+=z.hits;selected+=z.selected;hard+=rows.length;
 }}
console.log(JSON.stringify({wheel:[41,47,29,19,43,23],direction:"descending intervals, high-bit-first rows, direct CRT lifting on n, all individual universal witnesses re-evaluated",maskSubstitutions:verified.substitutions,conductorResidues:verified.congruences,positiveHits:total,individuallyValidatedGroupHits:selected,individuallyValidatedHardWitnesses:hard,blocks:out.reverse()},null,2));
