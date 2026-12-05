import { readFileSync } from 'node:fs';
import { verifySample227Tree, loadInputs } from './verify-sample-227-tree.mjs';

// Point labels use seven base-three digits for F_3^7. A table value is the prescribed
// vector sum x+y+z on the unique block through a pair with the given difference.
function verifySecondaryRows(rowMap, certificates) {
  const require=(p,m)=>{if(!p) throw new Error(m)};
  const valid=x=>Number.isInteger(x)&&x>=0&&x<2187;
  const add=(a,b)=>{
    let s=0;
    for(let p=1;p<2187;p*=3){s+=p*((a%3+b%3)%3);a=Math.floor(a/3);b=Math.floor(b/3);}
    return s;
  };
  const neg=Array.from({length:2187},(_,a)=>add(a,a));
  const sub=(a,b)=>add(a,neg[b]);
  const span=vectors=>{
    const space=new Set([0]);
    for(const d of vectors)if(!space.has(d)){
      const base=[...space];
      for(const x of base){space.add(add(x,d));space.add(sub(x,d));}
    }
    return space;
  };
  const checked=new Set(),mechanisms={};
  for(const record of certificates){
    const id=record.file+'|'+record.key, row=rowMap.get(id);
    require(row && !checked.has(id),'Missing or repeated secondary placement');
    checked.add(id);
    const D=row.table.slice();
    const triple=xs=>Array.isArray(xs)&&xs.length===3&&xs.every(valid)&&new Set(xs).size===3;
    function nonlinear(xs){
      if(!triple(xs))return false;
      const [x,y,z]=xs,total=add(x,add(y,z));
      return [sub(x,y),sub(y,z),sub(z,x)].some(d=>D[d]>=0&&D[d]!==total);
    }
    function closure(seeds){
      const set=new Set(seeds),points=[...set];
      for(let j=0;j<points.length&&points.length<28;j++)for(let k=0;k<j&&points.length<28;k++){
        const x=points[j],y=points[k],d=D[sub(x,y)];if(d<0)continue;
        const z=sub(d,add(x,y));if(!set.has(z)){set.add(z);points.push(z);}
      }
      return set;
    }
    function plane(seed,steps){
      require(nonlinear(seed),'A fragment must start from a known noncollinear triple');
      let pts=closure(seed);
      for(const step of steps || []){
        if(pts.size>=28)break;
        require(nonlinear(step.shared)&&step.shared.every(x=>pts.has(x)),'Invalid common triple');
        if(step.period!==undefined){
          const [x,y,z]=step.shared,d=step.period;
          require(add(x,add(y,z))===0 && d===sub(y,x),'Invalid affine-line period');
          const moved=[...pts];
          for(const u of moved){pts.add(add(u,d));pts.add(sub(u,d));}
        }else{
          require(nonlinear(step.seed),'The second fragment must start from a known noncollinear triple');
          const other=closure(step.seed);
          require(step.shared.every(x=>other.has(x)),'Second fragment misses the common triple');
          for(const p of other)pts.add(p);
        }
        if(pts.size<28)pts=closure(pts);
      }
      return pts;
    }
    function nativeWitness(cert) {
      const pts=plane(cert.seed,cert.steps);
      require(triple(cert.line)&&cert.line.every(x=>pts.has(x)),'Claimed affine line lies outside the fragment');
      const [x,y,z]=cert.line;
      require(add(x,add(y,z))===0 && cert.direction===Math.min(sub(x,y),sub(y,x)),'Incorrect affine line or direction');
      require(span([...pts].map(p=>sub(p,cert.seed[0]))).size>=81,'Affine span has dimension below four');
      return cert.direction;
    }
    for(const batch of record.forced||[]){
      // Each witness in a round must hold using only previously established rounds.
      const dirs=batch.map(nativeWitness);
      require(dirs.every(d=>D[d]===-1 && D[neg[d]]===-1) && new Set(dirs).size===dirs.length,'Spurious inferred native direction');
      for(const d of dirs)D[d]=D[neg[d]]=0;
    }
    const result=record.conclusion;
    if(result.type==='plane'){
      require(plane(result.seed,result.steps).size>=28,'The final plane has fewer than 28 forced points');
    }else if(result.type==='native-cap'){
      const [a,b,c]=result.directions;
      require([a,b,c].every(d=>valid(d)&&d>0&&d<neg[d]&&D[d]===0) &&
        new Set(result.directions).size===3 && span([a,b,c]).size===9,'Invalid three collinear native directions in the cap');
    }else if(result.type==='long-direction'){
      require(D[nativeWitness(result.evidence)]>0,'The forced native direction was not prescribed long');
    }else if(result.type==='host-intersection'){
      const [g,h]=result.defects;
      function support(d){
        let u = -1;
        for(let e=1;e<2187;e++)if(D[e]===d && e!==d && e!==neg[d]){u=e;break;}
        require(u>=0 && d>0,'Missing known long support');
        const G=span([u,d]);
        require(G.size===9 && [...G].every(v=>v===0||v===d||v===neg[d]||D[v]===d),'Malformed nine-point vector support');
        return G;
      }
      const G=support(g),Q=support(h),pts=plane(result.seed,[]);
      require(result.seed.includes(0) && nonlinear(result.shared_noncollinear) &&
        result.shared_noncollinear.every(x=>pts.has(x)&&G.has(sub(x,result.shared_noncollinear[0]))),
        'The forced plane does not contain a noncollinear triple in one support coset');
      require(pts.has(result.extra)&&!G.has(result.extra),'Missing exterior generator for the vector host');
      const H=span([...G,result.extra]),meet=[...Q].filter(x=>H.has(x)).sort((a,b)=>a-b);
      require(H.size===27 && meet.length>1 && meet.length<9 && JSON.stringify(meet)===JSON.stringify(result.intersection),'Long support intersects its required host improperly');
    }else throw new Error('Unknown secondary certificate');
    const label=result.type+(record.forced?.length?' after forced native directions':'');
    mechanisms[label]=(mechanisms[label]||0)+1;
  }
  require(checked.size === rowMap.size, 'At least one secondary case lacks a certificate');
  return {secondary_rows_available:rowMap.size,independently_verified:checked.size,mechanisms};
}

const rows=new Map();
const tree=verifySample227Tree(loadInputs(), row=>{
  const key=row.file+'|'+row.key;
  if(rows.has(key))throw new Error('Duplicate secondary case in the tree');
  rows.set(key,row);
});
const packet=JSON.parse(readFileSync(new URL('sample-227-secondary-certificates.json',import.meta.url),'utf8'));
const secondary=verifySecondaryRows(rows,packet.certificates);
const rejections=tree.direct_28_point_contradictions+secondary.independently_verified;
if(rejections+tree.linked_children!==tree.signed_placements)throw new Error('Incomplete search tree');
console.log(JSON.stringify({signed_placements:tree.signed_placements,linked_internal_edges:tree.linked_children,verified_rejections:rejections,direct_triangle_contradictions:tree.direct_28_point_contradictions,secondary},null,2));
