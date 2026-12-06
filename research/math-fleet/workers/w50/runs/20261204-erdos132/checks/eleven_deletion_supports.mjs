import {readFileSync} from 'node:fs';

const data = JSON.parse(readFileSync(new URL('../finite/ten-site-five-distance-words.json', import.meta.url), 'utf8'));
const catalogue = data.models.map(({index, word}) => ({i: index, w: [...word].map(Number)}));

function deletionSupports(catalogue) {
  const counts=w=>{const h=Array(5).fill(0);for(const c of w)h[c]++;return h;};
  const signature=h=>h.slice().sort((x,y)=>x-y).join(',');
  const allowed=new Set(catalogue.map(c=>signature(counts(c.w))));
  const profiles=[];function compose(partial,remain){if(partial.length===4){profiles.push([...partial,remain]);return;}for(let i=0;i<=remain;i++)compose([...partial,i],remain-i);}compose([],10);
  let rareCases=0,emptySupport=0,availability=0,hall=0,survive=0;const examples=[];
  for(const {w,i} of catalogue){
    let rows=Array.from({length:10},()=>Array(5).fill(0));let e=0;
    for(let a=0;a<10;a++)for(let b=a+1;b<10;b++){const c=w[e++];rows[a][c]++;rows[b][c]++;}
    const base=counts(w);
    for(const added of profiles){
      const full=base.map((n,c)=>n+added[c]);
      if(full.filter(x=>x<=11).length>1)continue;
      rareCases++;
      const possible=rows.map(d=>added.map((n,c)=>{
        if(!n)return -1;
        const after=full.map((v,j)=>v-d[j]-(j===c?1:0));return allowed.has(signature(after))?c:-1;
      }).filter(c=>c>=0));
      if(possible.some(p=>p.length===0)){emptySupport++;continue;}
      if(added.some((n,c)=>possible.filter(p=>p.includes(c)).length<n)){availability++;continue;}
      let accepts=true;
      for(let mask=1;mask<32;mask++){let need=0;for(let c=0;c<5;c++)if(mask>>c&1)need+=added[c];
        const supply=possible.filter(p=>p.some(c=>mask>>c&1)).length;if(need>supply){accepts=false;break;}}
      if(!accepts){hall++;continue;}survive++;examples.push({i,added,full,possible});
    }
  }
  return {catalogue:catalogue.length,frequency_profiles:allowed.size,incident_multisets:profiles.length,full_tests:catalogue.length*profiles.length,one_rare_extensions:rareCases,excluded_by_impossible_vertex:emptySupport,excluded_by_one_color_capacity:availability,excluded_by_hall:hall,remaining:survive,examples:examples.slice(0,3)};
}

console.log(JSON.stringify(deletionSupports(catalogue), null, 2));
