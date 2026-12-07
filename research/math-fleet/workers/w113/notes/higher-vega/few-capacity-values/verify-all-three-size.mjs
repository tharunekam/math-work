import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {makeHost,automorphisms,graphSets,groupedGeometry,standardRules,threeSafety,confirmRecipe,replayMarked} from './three-capacity-geometry.mjs';

function tripleIndex(A,k){
 const n=A.length,full=(1<<n)-1,weight=new Uint8Array(full+1),orbit=automorphisms(A);
 for(let i=1;i<=full;i++)weight[i]=weight[i&(i-1)]+1;
 const maps=orbit.map(p=>{const V=new Uint16Array(full+1);for(let m=1;m<=full;m++){const low=m&-m;V[m]=V[m-low]|(1<<p[31-Math.clz32(low)]);}return V;});
 const first=[];for(let i=1;i<=full;i++)if(weight[i]===k&&maps.every(p=>p[i]>=i))first.push(i);
 const precedes=(a,b)=>weight[a]<weight[b]||weight[a]===weight[b]&&a<b;
 function bucket(m){const rem=full^m,out=[];
  for(let p=(rem-1)&rem;p;p=(p-1)&rem){const q=rem^p;if(!precedes(m,p)||!precedes(p,q))continue;let least=true;
   for(let t=0;t<maps.length;t++){
    const a=maps[t][m],b=maps[t][p],c=maps[t][q];let mi=a,sec=b,last=c;
    if(precedes(sec,mi))[sec,mi]=[mi,sec];if(precedes(last,sec))[last,sec]=[sec,last];if(precedes(sec,mi))[sec,mi]=[mi,sec];
    if(mi<m||mi===m&&sec<p){least=false;break;}
   }if(least)out.push(p);
  }return out;}
 return {first,bucket};
}

function burnside(A) {
  const n=A.length,group=automorphisms(A),colorPerms=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
  const totals=Array(n+1).fill(0);
  for(const p of group){
    const seen=new Uint8Array(n),cycles=[];
    for(let i=0;i<n;i++)if(!seen[i]){let j=i,size=0;do{seen[j]=1;j=p[j];size++;}while(j!==i);cycles.push(size);}
    for(const sigma of colorPerms){
      let dp=new Map([[0,1]]);
      for(const length of cycles){
        const next=new Map(),ways=[];
        for(let first=0;first<3;first++){let c=first;const multiplicities=[0,0,0];for(let j=0;j<length;j++){multiplicities[c]++;c=sigma[c];}
          if(c===first)ways.push(multiplicities[0]*(n+1)+multiplicities[1]);
        }
        for(const [state,count] of dp)for(const contribution of ways)next.set(state+contribution,(next.get(state+contribution)||0)+count);
        dp=next;
      }
      for(const [state,count] of dp){const a=Math.floor(state/(n+1)),b=state%(n+1),c=n-a-b;if(a&&b&&c)totals[Math.min(a,b,c)]+=count;}
    }
  }
  return totals.map(count=>{if(count%(6*group.length)!==0)throw Error('nonintegral orbit count');return count/(6*group.length);});
}

const read=file=>JSON.parse(readFileSync(new URL(file,import.meta.url),'utf8'));
function replayGroupCategory(host,k,packet){
 const A=makeHost(host),g=graphSets(A),I=tripleIndex(A,k),P=standardRules(A,g),cache=[],full=(1<<A.length)-1;
 const alt=new Map(packet.map(([m,p,r])=>[m+','+p,r]));if(alt.size!==packet.length)throw Error('duplicate partition');
 const stats={host,minimum_group_size:k,representatives:0,empty:0,standard_single_policy:0,extra_regions:0,polygons_pulled:0,bisections:0,portfolio_leaves:0,portfolio_terms:0,physical_leaves:0};
 for(const m of I.first)for(const p of I.bucket(m)){
  stats.representatives++;const D=groupedGeometry(A,g,[m,p,full^m^p]),W=D.W,key=m+','+p;
  if(!W.length){stats.empty++;continue;}
  if(alt.has(key)){confirmRecipe(A,W,alt.get(key),D,stats);alt.delete(key);stats.extra_regions++;continue;}
  const ok=cache.find(q=>threeSafety(A,W,[q]))||P.find(q=>!cache.includes(q)&&threeSafety(A,W,[q]));
  if(!ok)throw Error('unproved physical profile '+host+' '+key);if(!cache.includes(ok))cache.push(ok);stats.standard_single_policy++;
 }
 if(alt.size)throw Error('unmatched partition certificate');
 if(burnside(A)[k]!==stats.representatives)throw Error('independent orbit census disagrees');
 return stats;
}
function replayHost(host,requested) {
 if(host!=='vega'&&host!=='marks')throw Error('unknown original graph');const counts=burnside(makeHost(host)),rows=[];
 for(const k of requested){if(!Number.isInteger(k)||k<1||k>5)throw Error('invalid minimum group size');
  if(k===1){const source=read('one-distinguished-three-size-portfolios.json')[host];rows.push({host,minimum_group_size:k,representatives:counts[1],distinguished_replay:replayMarked(host,source)});}
  else rows.push(replayGroupCategory(host,k,read('three-size/'+host+'-'+k+'.json')));}
 return rows;
}
if(process.argv[1]===fileURLToPath(import.meta.url)){
 const hosts=process.argv[2]?[process.argv[2]]:['vega','marks'],ks=process.argv[3]?[Number(process.argv[3])]:[1,2,3,4,5];
 console.log(JSON.stringify(hosts.flatMap(h=>replayHost(h,ks)),null,2));
}
export {burnside, tripleIndex, replayGroupCategory, replayHost};
