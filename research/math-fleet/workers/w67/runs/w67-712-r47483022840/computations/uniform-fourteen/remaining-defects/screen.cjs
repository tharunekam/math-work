function profiles(h) {
 const m=(1<<h)-1,cnt=Array(m+1).fill(0),deg=Array(h).fill(0),seen=new Set(),rows=[],perms=[];
 function permutations(a){if(a.length===h){perms.push(Array.from({length:m+1},(_,s)=>a.reduce((t,j,i)=>t+(((s>>i)&1)<<j),0)));return;}
 for(let i=0;i<h;i++)if(!a.includes(i))permutations([...a,i]);}
 permutations([]);
 function add(s,n){if(s>0){let high=3;for(let j=0;j<h;j++)if(s>>j&1)high=Math.min(high,3-deg[j]);
   if(!(s&(s-1))){let j=31-Math.clz32(s);cnt[s]=3-deg[j];deg[j]+=cnt[s];add(s-1,n+cnt[s]);deg[j]-=cnt[s];return;}
   for(let c=0;c<=high;c++){cnt[s]=c;for(let j=0;j<h;j++)if(s>>j&1)deg[j]+=c;add(s-1,n+c);for(let j=0;j<h;j++)if(s>>j&1)deg[j]-=c;}return;}
   if(n>14)return;cnt[0]=14-n;const id=cnt.join(',');if(seen.has(id))return;for(const p of perms)seen.add(p.map(v=>cnt[v]).join(','));
   const pc=x=>{let s=0;for(;x;x&=x-1)s++;return s;},labels=[];for(let s=0;s<=m;s++)for(let j=0;j<cnt[s];j++)labels.push(s);
   labels.sort((a,b)=>pc(b)-pc(a)||b-a);const triples=Array(h).fill(0);labels.forEach((s,i)=>{for(let j=0;j<h;j++)if(s>>j&1)triples[j]|=1<<i;});
   if(new Set(triples).size!==h)return;
   let covers=[];function cover(mask,j){while(j<h&&(mask&triples[j]))j++;if(j===h){covers.push(mask);return;}for(let t=triples[j];t;t&=t-1)cover(mask|(t&-t),j+1);}
   cover(0,0);covers=[...new Set(covers)];const minimal=covers.filter(a=>!covers.some(b=>a!==b&&(a&b)===b));
   rows.push({key:id,labels,H:labels.map(pc),cs:minimal,triples});}
 add(m,0);return rows;
}
function profilePossible(row,h){
  const {labels,H,cs}=row, choices=h===4?[[-1,-1,1,1]]:h===5?[[-1,1]]:[[]];
  for(const shape of choices){
    const counts=new Map(),u=[];for(const x of shape.concat(Array(14-shape.length).fill(0)))counts.set(x,1+(counts.get(x)||0));
    function signs(i){if(i<14){for(const [x,k] of counts)if(k&&(!i||labels[i]!==labels[i-1]||x>=u[i-1])){
        u.push(x);counts.set(x,k-1);if(signs(i+1))return true;counts.set(x,k);u.pop();}return false;}
      const opts=[],max=[];for(let j=0;j<14;j++){
        const sorted=u.filter((_,i)=>i!==j).sort((a,b)=>a-b),o=[];
        for(let b=2;b<=5;b++){const inn=8-u[j]-b;if(inn<0||inn>13)continue;
          const c=4*b-10-H[j]-u[j]*(u[j]+1)/2;
          const lo=Math.max(0,c-sorted.slice(13-inn).reduce((a,x)=>a+x,0));
          const hi=Math.min(10,Math.floor((4+b-2*u[j])/2),c-sorted.slice(0,inn).reduce((a,x)=>a+x,0));
          if(lo<=hi)o.push([b,lo,hi]);}
        if(!o.length)return false;opts.push(o);max.push(o[o.length-1][0]);}
      const b=[];function put(j,sum,lo,hi){
        if(lo>10||sum+2*(14-j)>42||sum+5*(14-j)<42)return false;
        for(const m of cs){let cost=0;for(let a=0;a<14;a++)if(m>>a&1)cost+=(a<j?b[a]:max[a])-1;
          if(cost<7)return false;}
        if(j===14)return sum===42&&hi>=10;
        for(const [x,l,h] of opts[j]){if(j&&labels[j]===labels[j-1]&&u[j]===u[j-1]&&x<b[j-1])continue;
          b.push(x);if(put(j+1,sum+x,lo+l,hi+h))return true;b.pop();}return false;}
      return put(0,0,0,0);}
    if(signs(0))return true;
  }return false;
}
const rows=[4,5].map(h=>profiles(h).map(r=>({key:r.key,ts:r.triples,passes:profilePossible(r,h)})));
if(rows[0].filter(r=>r.passes).length!==8||rows[1].filter(r=>r.passes).length!==7)throw Error('sieve discrepancy');
console.log(JSON.stringify(rows));
