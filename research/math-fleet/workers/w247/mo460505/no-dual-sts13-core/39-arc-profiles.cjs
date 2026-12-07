'use strict';
const assert=require('node:assert/strict');
function nearCoreTypes(){
  const E=[];for(let a=0;a<6;a++)for(let b=a+1;b<6;b++)if((b-a)!==1&&b-a!==5)E.push([a,b]);
  const odd=[[0,2,4],[1,3,5]],keys=new Map,completionCounts=[0,0,0],seedCounts=[0,0,0];
  const find=(a,b)=>a<b?7*a+b:7*b+a;const g=[];
  for(let s=0;s<6;s++)for(let sign of [1,-1]){const p=Array.from({length:6},(_,i)=>(s+sign*i+12)%6);
    if([0,2,4].every(i=>(p[i]>>1)===(p[i+1]>>1)))g.push(p);}
  const perm=(a)=>a.length?a.flatMap((v,j)=>perm(a.filter((_,k)=>j!==k)).map(s=>[v,...s])):[[]];
  const matchings=new Map;
  function matches(mask){if(matchings.has(mask))return matchings.get(mask);if(!mask)return[[]];let b=mask&-mask,i=31-Math.clz32(b),S=mask^b,ans=[];
    for(let j=i+1;j<7;j++)if(S>>j&1)for(const r of matches(S^(1<<j)))ans.push([[i,j],...r]);
    matchings.set(mask,ans);return ans;
  }
  function canonical(L){
    let best;
    for(const p of g){const l=L.map(q=>q.map(v=>v<6?p[v]:v).sort((x,y)=>x-y)).sort((x,y)=>x[0]-y[0]||x[1]-y[1]||x[2]-y[2]),map=new Map;
      for(const t of l)if(t[1]<6&&t[2]>=6&&!map.has(t[2]))map.set(t[2],6+map.size);
      let free=Array.from({length:7},(_,i)=>i+6).filter(v=>!map.has(v)),n=map.size;
      for(const s of perm(free)){for(let j=0;j<s.length;j++)map.set(s[j],6+n+j);
        let k=l.map(q=>q.map(v=>v<6?v:map.get(v)).sort((a,b)=>a-b).map(v=>v.toString(16)).join('')).sort().join('/');
        if(best===undefined||k<best)best=k;
        for(const j of s)map.delete(j);
      }
    }
    return best;
  }
  for(let pat=0;pat<4;pat++){
    const T=odd.filter((_,i)=>pat>>i&1),A=E.filter(([a,b])=>!T.some(q=>q.includes(a)&&q.includes(b))),deg=new Uint8Array(6),rows=T.map(r=>r.slice()),used=new Uint8Array(49);
    function remaining(i){
      if(i===6){let missing=[];for(let a=0;a<7;a++)for(let b=a+1;b<7;b++)if(!used[find(a,b)])missing.push([a,b]);const rest=[];
        function triangles(rem){if(!rem.length){completionCounts[T.length]++;const k=canonical([...rows,...rest]);keys.set(k,T.length);return;}
          let [a,b]=rem[0];for(let w=b+1;w<7;w++){const hit=new Set([find(a,b),find(a,w),find(b,w)]);let rr=rem.filter(([x,y])=>!hit.has(find(x,y)));
            if(rr.length!==rem.length-3)continue;rest.push([6+a,6+b,6+w]);triangles(rr);rest.pop();}
        }
        triangles(missing);return;
      }
      for(const m of matches(127^deg[i])){if(m.some(([a,b])=>used[find(a,b)]))continue;
        for(const [a,b] of m){used[find(a,b)]=1;rows.push([i,6+a,6+b]);}
        remaining(i+1);
        for(const [a,b] of m){used[find(a,b)]=0;rows.pop();}
      }
    }
    function paint(i,n){
      if(i===A.length){seedCounts[T.length]++;remaining(0);return;}
      let [a,b]=A[i];for(let x=0;x<=Math.min(n,6);x++){let w=1<<x;if((deg[a]|deg[b])&w)continue;deg[a]|=w;deg[b]|=w;rows.push([a,b,6+x]);paint(i+1,Math.max(n,x+1));rows.pop();deg[a]^=w;deg[b]^=w;}
    }
    paint(0,0);
  }
  return {seedCounts,completionCounts,profiles:[...keys]};
}

function nearSecantSolve(key,type,center=0,limit=1e7){
  const core=key.split('/').map(s=>[...s].reduce((m,c)=>m|(1<<parseInt(c,16)),0));
  const H=[3,12,48],groups=[];
  if(type===0){groups.push([7,1]);for(let h=0;h<3;h++)groups.push([1<<h,4]);}
  if(type===1){for(let y=0;y<3;y++)if(y!==center)groups.push([(1<<center)|(1<<y),1]);for(let y=0;y<3;y++)groups.push([1<<y,y===center?3:4]);}
  if(type===2){groups.push([3,1],[5,1],[6,1],[0,1],[1,3],[2,3],[4,3]);}
  const target=groups.map(a=>a[1]),opts=[],inc=Array.from({length:24},()=>[]);let n=0,cut=false,sol;
  for(let j=0;j<groups.length;j++){
    const sel=groups[j][0],h=H.reduce((s,u,i)=>(sel>>i&1)?s|u:s,0),
      need=3-[0,1,2].filter(i=>sel>>i&1).length;
    function rr(start,q,used,inds){if(q===need){if(!inds.length)return;const k=opts.length,b=inds.reduce((m,x)=>m|1<<x,0);
      opts.push({g:j,b});for(let i of inds)inc[i].push(k);return;}
      for(let i=start;i<24;i++)if(!(used&core[i]))rr(i+1,q+1,used|core[i],[...inds,i]);}
    rr(0,0,h,[]);
  }
  const counts=target.slice(),chosen=[];
  for(let j=0;j<groups.length;j++)if(groups[j][0]===7)counts[j]=0;
  function go(left){if(++n>limit){cut=true;return false;}if(!left){if(counts.some(x=>x))throw Error('unfilled');sol=chosen.map(i=>[groups[opts[i].g][0],opts[i].b]);if(type===0)sol.push([7,0]);return true;}
    let best=null,z=left;while(z){let bit=z&-z,i=31-Math.clz32(bit);z^=bit;const w=[];for(let k of inc[i]){const e=opts[k];if(counts[e.g]&&(e.b&left)===e.b)w.push(k);if(best&&w.length>=best.length)break;}if(!w.length)return false;if(!best||w.length<best.length)best=w;}
    for(let k of best){const e=opts[k];counts[e.g]--;chosen.push(k);if(go(left^e.b))return true;chosen.pop();counts[e.g]++;if(cut)return false;}return false;}
  go((1<<24)-1);return{nodes:n,cut,sol};
}
const z=nearCoreTypes();
assert.deepEqual(z.seedCounts,[502,30,5]);
assert.deepEqual(z.completionCounts,[1512,880,960]);
assert.equal(z.profiles.length,365);
const stored=require('./39-arc-profiles.json');
assert.deepEqual(z.profiles,stored.profiles);
for(const [i,[k,t]] of z.profiles.entries()){
 const cols=[[0,0],[1,0],[1,1],[1,2],[2,0]].map(([a,b])=>{const result=nearSecantSolve(k,a,b,Infinity);assert.equal(result.cut,false);return [result.nodes,Number(!!result.sol)];});
 assert.deepEqual([t,...cols],stored.decoration[i]);
}
console.log(JSON.stringify({candidateSystems:365,allAdmitLocalThreeSecants:true}));
