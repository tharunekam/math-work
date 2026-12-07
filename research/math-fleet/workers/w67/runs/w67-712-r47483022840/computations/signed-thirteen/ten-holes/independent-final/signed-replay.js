function signedContradiction(S){
 const point=Array.from({length:13},(_,i)=>i),holes=Array.from({length:10},(_,h)=>point.reduce((m,v)=>m|((S[v]>>h&1)<<v),0)),P=Array(8192).fill(0);
 for(let i=1;i<=8191;i++)P[i]=P[i>>1]+(i&1);if(new Set(holes).size!==10||holes.some(h=>P[h]!==3))throw Error("invalid marked family");
 const C=(n,h)=>{const ordinary=n<=6?[0,0,0,h?0:1,3,7,14][n]:n===7?(h?23:22):n===8?Math.min(36,34+h):n===9?Math.min(54,48+2*h):n===10?[66,68,70,72,74,73,75][Math.min(h,6)]:n===11?[89,92,94,96,98,100,100,101,101,102][Math.min(h,9)]:n===12?[120,122,123,126,127,128,130,131,132,132,134,134,136][Math.min(h,12)]:171;return ordinary-h;};
 const H=new Uint8Array(8192);for(let m=0;m<=8191;m++)for(const h of holes)H[m]+=+((h&m)===h);
 const min=new Int16Array(8192),max=new Int16Array(8192),ts=[],rows=[];for(let m=0;m<=8191;m++){
 const k=P[m];if(k<3||k>9)continue;const s=P[m&3],required=161-37*k+3*k*(k-1)+(k-2)*s-9*(s===2),l=required-C(13-k,H[8191^m]),u=C(k,H[m]);
 if(l>u)return {kind:"subset",m,l,u};if(k===3){ts.push(m);min[m]=Math.max(l,H[m]?-1:0);max[m]=Math.min(u,H[m]?-1:1);if(min[m]>max[m])return{kind:"triple",m};}
 else rows.push({m,l,u});}
 // Reverse size order makes the propagation independent of the numeric-order primary checker.
 rows.sort((a,b)=>P[b.m]-P[a.m]||b.m-a.m);for(const r of rows){r.T=ts.filter(t=>(r.m&t)===t);}
 let changes=true,passes=0;while(changes){changes=false;passes++;for(const r of rows){let a=0,b=0;for(const t of r.T){a+=min[t];b+=max[t];}
 if(a>r.u||b<r.l)return {kind:"forced",m:r.m,a,b,l:r.l,u:r.u,passes};
 if(a===r.u)for(const t of r.T){if(max[t]!==min[t]){max[t]=min[t];changes=true;}}
 if(b===r.l)for(const t of r.T){if(max[t]!==min[t]){min[t]=max[t];changes=true;}}
 }}
 return {kind:"indeterminate"};}
function graphCheck(roster){const edges=Array.from({length:6},()=>Array(6).fill(0)),d=Array(6).fill(3),words=new Set();let labelled=0;
 function add(i,j){if(i===6){if(d.some(Boolean))throw Error("bad terminal");let k="";for(let a=0;a<6;a++)for(let b=0;b<a;b++)k+=edges[a][b];words.add(k);labelled++;return;}
 if(j===6){if(d[i]===0)add(i+1,i+2);return;}if(j>6){if(d[i]===0)add(i+1,i+2);return;}
 const max=Math.min(d[i],d[j]);for(let w=0;w<=max;w++){edges[i][j]=edges[j][i]=w;d[i]-=w;d[j]-=w;add(i,j+1);d[i]+=w;d[j]+=w;}edges[i][j]=edges[j][i]=0;}
 add(0,1);const covered=new Set();let duplicates=0;for(const item of roster){const o=new Set(),g=item.graph;
 function perm(p){if(p.length===6){const mat=Array.from({length:6},()=>Array(6).fill(0));for(const [a,b]of g){mat[p[a]][p[b]]++;mat[p[b]][p[a]]++;}const k=mat.flatMap((r,i)=>r.slice(0,i)).join("");if(!words.has(k))throw Error("extra graph");o.add(k);return;}for(let z=0;z<6;z++)if(!p.includes(z)){p.push(z);perm(p);p.pop();}}perm([]);
 for(const k of o){if(covered.has(k))duplicates++;covered.add(k);}}
 if(duplicates||covered.size!==labelled)throw Error("graph census mismatch");return {labelled,types:roster.length};
}
function markingCheck(item){const expected=new Map(),G=item.graph,all=511,key=S=>S.slice(0,3).concat(S.slice(3,7).sort((a,b)=>a-b),S.slice(7)).join(".");
 for(const c of item.cases){const k=key(c.S);if(expected.has(k))throw Error("duplicate marking");expected.set(k,0);}
 const pairs=[];for(let a=0;a<9;a++)for(let b=0;b<a;b++)if(!G[a].some(v=>G[b].includes(v)))pairs.push((1<<a)|(1<<b));
 for(let special=0;special<9;special++){const chosen=[];
 function pick(start,used){if(chosen.length===4){if(used!==all)throw Error("missing marked hole");const S=[1,1,1|(2<<special),...chosen.map(m=>m<<1),...Array.from({length:6},(_,i)=>G.reduce((t,e,j)=>t|(e.includes(i)?2<<j:0),0))],k=key(S);if(!expected.has(k))throw Error("missing marking");expected.set(k,expected.get(k)+1);return;}
 for(let k=start;k<pairs.length;k++)if(!(pairs[k]&used)){chosen.push(pairs[k]);pick(k+1,pairs[k]|used);chosen.pop();}}
 pick(0,1<<special);}
 if([...expected.values()].some(v=>v!==1))throw Error("extra marking");return expected.size;}
module.exports={signedContradiction,graphCheck,markingCheck};
