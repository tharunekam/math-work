import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';

function checkRegularHeavy() {
  const assert = (p, m) => { if (!p) throw Error(m); };
  const counters = {
    instances: 0, full_columns: 0, physical_degree_rows: 0,
    literal_edges: 0, light_bipartite_totals: 0, physical_pair_halves: 0,
    physical_alternating_halves: 0, heavy_twin_larger: 0, heavy_exception_larger: 0,
    heavy_balanced: 0, three_prefix_crossings_in_one: 0,
    three_prefix_crossings_in_two: 0, crosses_singleton_or_seam: 0,
    exact_upper_checks: 0
  };
  let worst = [0,1], worstHeavy = [0,1], witness, heavyWitness;
  function check(events) {
    const k = events.length;
    const v = [], full = [];
    for (let r=0;r<k;r++) {
      const e=events[r];
      if (Array.isArray(e)) {
        const ids=[];
        for (let a=0;a<6;a++) { ids.push(v.length); v.push({r,a,w:e[a%3],site:a*k+r}); }
        full.push({r,ids,m:e.map(x=>2*x)});
      } else {
        v.push({r,a:0,w:2*e,site:r});
      }
    }
    const W=v.reduce((s,x)=>s+x.w,0);
    assert(W%6===0 && W<=2000,'integer units and exact Number arithmetic');
    const edges=[], A=v.map(()=>v.map(()=>false));
    for(let i=0;i<v.length;i++)for(let j=0;j<i;j++) {
      const raw=Math.abs(v[i].site-v[j].site);
      const dist=Math.min(raw,6*k-raw);
      if(k<=dist && dist<2*k){edges.push([i,j]);A[i][j]=A[j][i]=true;}
    }
    for(let i=0;i<v.length;i++) {
      const degree=v.reduce((s,x,j)=>s+(A[i][j]?x.w:0),0);
      assert(3*degree===W,'occupied regularity from original Cayley differences');
    }
    function cost(y) {
      assert(y.every((x,i)=>Number.isSafeInteger(x)&&x>=0&&x<=2*v[i].w),'box in half units');
      assert(y.reduce((s,x)=>s+x,0)===W,'true half');
      return edges.reduce((s,[i,j])=>s+y[i]*y[j],0);
    }
    let best=Infinity;
    const stops=[];
    for(let j=0;j<3;j++){
      const selected=v.map(x=>x.a%3===(j+2)%3?2*x.w:0);
      let remaining=W-selected.reduce((s,x)=>s+x,0), end='seam';
      for(let r=0;r<k&&remaining>0;r++){
        const ids=v.map((x,i)=>x.r===r&&x.a%3===j?i:-1).filter(i=>i>=0);
        const cap=ids.reduce((s,i)=>s+2*v[i].w,0);
        if(cap>remaining)end=Array.isArray(events[r])?r:'singleton';
        for(const i of ids){const take=Math.min(remaining,2*v[i].w);selected[i]=take;remaining-=take;}
      }
      assert(remaining===0,'half prefix');best=Math.min(best,cost(selected));stops.push(end);
    }
    if(stops.some(x=>typeof x!=='number'))counters.crosses_singleton_or_seam++;
    else if(new Set(stops).size===1)counters.three_prefix_crossings_in_one++;
    else{assert(new Set(stops).size===2,'at most two full pivots');counters.three_prefix_crossings_in_two++;}
    for(const {r,ids,m} of full) {
      const P=m.reduce((s,x)=>s+x,0),D=m[0]-m[1],light=[[],[],[]];
      assert(m[1]===m[2],'two equal phases');
      for(let h=0;h<v.length;h++)if(v[h].r!==r) {
        const seen=ids.map((i,a)=>A[h][i]?a:-1).filter(a=>a>=0);
        assert(seen.length===2 && seen[1]-seen[0]===3,'one opposite pair');
        light[seen[0]].push(h);
      }
      for(let i=0;i<3;i++){
        const n=light[i].reduce((s,h)=>s+v[h].w,0);
        assert(6*n===2*W-3*P+3*m[i],'light class mass');
        assert(light[i].every(h=>light[i].every(j=>!A[h][j])),'light class independent');
      }
      const HE=edges.reduce((s,[i,j])=>s+((v[i].r===r&&v[j].r===r)?v[i].w*v[j].w:0),0);
      let LE=0;for(const i of light[1])for(const j of light[2])if(A[i][j])LE+=v[i].w*v[j].w;
      assert(6*HE===P*P-D*D && 18*LE===(W-P+D)**2,'literal two edge-mass identities');
      const shell=v.map(()=>0);
      for(let a=0;a<6;a+=2)shell[ids[a]]=2*v[ids[a]].w;
      for(const h of light[1])shell[h]=2*v[h].w;
      for(const h of light[0])shell[h]=v[h].w;
      let top=cost(shell);
      assert(9*top===W*W+P*W-2*P*P-(W-P)*D+D*D,'alternating exact cost');
      counters.physical_alternating_halves++;counters.light_bipartite_totals++;
      for(let j=0;j<3;j++)for(let h=0;h<3;h++)if(j!==h) {
        const other=3-j-h, residual=W/3-m[j]+m[h];
        if(residual<0||residual>2*m[h])continue;
        const y=v.map(()=>0);
        for(const x of light[other])y[x]=2*v[x].w;
        y[ids[j]]=2*v[ids[j]].w;y[ids[j+3]]=2*v[ids[j+3]].w;
        const first=Math.min(residual,2*v[ids[h]].w);y[ids[h]]=first;y[ids[h+3]]=residual-first;
        const E=cost(y);assert(E===m[j]*residual,'physical ordered pair exact cost');
        counters.physical_pair_halves++;top=Math.min(top,E);
      }
      if(3*P>=2*W) {
        if(D<0)counters.heavy_twin_larger++;else if(D>0)counters.heavy_exception_larger++;else counters.heavy_balanced++;
        assert(162*top*top<=W**4,'heavy sharp uniform analytic bound');
        if(top*worstHeavy[1]>worstHeavy[0]*4*W*W){worstHeavy=[top,4*W*W];heavyWitness=events;}
      }
      best=Math.min(best,top);
    }
    assert(162*best*best<=W**4,'complete physical bound');
    if(best*worst[1]>worst[0]*4*W*W){worst=[best,4*W*W];witness=events;}
    counters.instances++;counters.literal_edges+=edges.length;counters.physical_degree_rows+=v.length;
    counters.full_columns+=full.length;counters.exact_upper_checks++;
  }
  const uni=t=>[t,t,t];
  for(const a of [1,3,7,12,19,25,35,46,53])for(const b of [1,2,5,9,15,22])check([uni(a),uni(b)]);
  for(let s=1;s<=4;s++)for(const a of [2*s+1,2*s+4,2*s+13,2*s+44])
    for(const c of [1,3,8,19,47]) {
      check([s,[a-2*s,a,a],s,uni(c)]);
      check([uni(c),s,[a-2*s,a,a],s]);
      for(const b of [1,3,9,35,64]) {
        const z=2*s+c;check([s,[a-2*s,a,a],[b+2*s,b,b],[z-2*s,z,z],s]);
      }
    }
  for(const n of ['three_prefix_crossings_in_one','three_prefix_crossings_in_two','crosses_singleton_or_seam',
                  'heavy_twin_larger','heavy_exception_larger','heavy_balanced'])assert(counters[n]>0,n);
  return {counters,maximum_sampled_cost:worst,witness,maximum_sampled_heavy_policy_cost:worstHeavy,
          heavy_witness:heavyWitness,all_real_cap:'1/(36*sqrt(2))',squared_cap:'1/2592'};
}

const data = checkRegularHeavy();
data.source_sha256=createHash('sha256').update(readFileSync(new URL(import.meta.url))).digest('hex');
console.log(JSON.stringify(data));
