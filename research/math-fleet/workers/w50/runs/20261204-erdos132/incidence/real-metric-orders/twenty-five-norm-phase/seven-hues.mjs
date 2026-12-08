// Enumerate rich seven-hue supports with one designated monochromatic norm.
const q=5, mod=x=>(x%5+5)%5, V=Array.from({length:25},(_,i)=>i);
const pack=(x,y)=>mod(x)+5*mod(y), sub=(a,b)=>pack(a%5-b%5,(a/5|0)-(b/5|0));
const mul=(a,b)=>pack((a%5)*(b%5)-2*(a/5|0)*(b/5|0),(a%5)*(b/5|0)+(b%5)*(a/5|0));
const cj=a=>pack(a%5,-(a/5|0)), dot=(a,b)=>mod((a%5)*(b%5)+2*(a/5|0)*(b/5|0));
const H=V.filter(i=>dot(i,i)===1), b=i=>2**i;
const orientationSets=[1,5].map(scale=>H.map(x=>mul(x,scale)).filter(x=>x<sub(0,x)));
const norms=V.map(i=>V.map(j=>dot(sub(i,j),sub(i,j))));
const adj=V.map(i=>V.reduce((a,j)=>a+(norms[i][j]===1?b(j):0),0));
const transforms=H.flatMap(h=>[V.map(x=>mul(h,x)),V.map(x=>mul(h,cj(x)))]);
const pop=v=>{v-=(v>>>1)&0x55555555;v=(v&0x33333333)+((v>>>2)&0x33333333);return ((v+(v>>>4)&0x0f0f0f0f)*0x01010101)>>>24;};
const counts=Array.from({length:14},(_,c)=>({c,through_zero:0,orbits:0,doublet_supports:0,visited:0,leaves:0,witnesses:[]}));
const seen=new Set();
function process(S,m){
  const c=S.length, row=counts[c];row.through_zero++;
  if(seen.has(m))return;
  row.orbits++;
  for(const origin of S)for(const g of transforms){
    let orbit=0;for(const x of S)orbit|=b(g[sub(x,origin)]);
    seen.add(orbit);
  }
  const t=16-c;
  for(const O of orientationSets){
    const opts=S.map(x=>O.filter(u=>S.every(y=>norms[x][y]!==1||dot(sub(y,x),u)===0)));
    if(opts.filter(a=>a.length).length<t)continue;
    row.doublet_supports++;
    // Count all three remaining norms independently, with norm one pinned to a single hue.
    const initial=[0,1,1,1,1], axes=new Map();
    function extend(start,left,lower){
      row.visited++;
      if(!left){row.leaves++;if(row.witnesses.length<3)row.witnesses.push({S:[...S],axes:[...axes],lower});return;}
      for(let i=start;i<=c-left;i++){
        const x=S[i];
        for(const u of opts[i]){
          let lo=lower.slice(),bad=false;
          for(const y of S){
            if(y===x)continue;
            const d=sub(x,y),h=dot(d,d),p=dot(d,u),v=axes.get(y);
            let need=p?2:1;
            if(v!==undefined){
              const r=dot(d,v);
              const variations=new Set([0,p,r,mod(p+r)]);
              need=Math.max(2,variations.size);
            }
            if(need>lo[h])lo[h]=need;
            if(lo[1]>1||lo[1]+lo[2]+lo[3]+lo[4]>7){bad=true;break;}
          }
          if(bad)continue;
          axes.set(x,u);extend(i+1,left-1,lo);axes.delete(x);
        }
      }
    }
    extend(0,t,initial);
  }
}
function enumerate(S,m,candidates){
  if(S.length>=9)process(S,m);
  if(S.length===13)return;
  while(candidates){
    if(S.length+pop(candidates)<9)break;
    const bit=candidates&-candidates,x=31-Math.clz32(bit);candidates^=bit;
    let next=candidates,z=adj[x]&m;
    while(z){const e=z&-z,y=31-Math.clz32(e);z^=e;next&=~(adj[x]&adj[y]);}
    S.push(x);enumerate(S,m|bit,next);S.pop();
  }
}
enumerate([0],1,2**25-2);
console.log(JSON.stringify({field:"F25",designated_single_norm:1,budget:7,counts:counts.slice(9)},null,2));
