import {readFileSync} from 'node:fs';
const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url)));
function audit(data, reps, embeddings) {
  const fail = message => { throw Error(message); };
  const need = (claim, message) => { if (!claim) fail(message); };
  function graph(i) {
    const n = 3*i-1, edges = [];
    for(let u=0;u<n;u++) {
      for(let v=u+1;v<n;v++) if(i<=v-u && v-u<=2*i-1) edges.push([u,v]);
      const pair = u<i ? [0,3] : u<2*i ? [1,4] : [2,5];
      for(const t of pair) edges.push([u,n+t]);
    }
    for(let j=0;j<6;j++) {
      edges.push([n+j,n+(j+1)%6]);
      edges.push([n+j,n+6+(j%2)]);
    }
    edges.push([n+6,n+7]);
    return {order:n+8,edges};
  }
  const key=(x,y)=>Math.min(x,y)+","+Math.max(x,y);
  const sortEdges=edges=>edges.map(([x,y])=>key(x,y)).sort().join(";");
  const v3=graph(3), v4=graph(4), g17={order:10,edges:reps.templates[0].edges};
  need(sortEdges(reps.registered_edges)===sortEdges(v3.edges),"registered Vega edge list");
  need(g17.edges.length===17 && reps.templates[0].representative===735071281600,"ten-class representative");
  let checked_edges=0;
  function check(mask, map, source, target, deleted) {
    const targetEdges=new Set(target.edges.map(([x,y])=>key(x,y)));
    need(Number.isInteger(mask)&&mask>0&&mask<(1<<source.order),"support");
    need(map.length===source.order,"map length");
    for(let x=0;x<source.order;x++) {
      const y=map[x];
      if((mask>>x)&1) need(Number.isInteger(y)&&0<=y&&y<target.order&&y!==deleted,"forbidden image");
      else need(y===-1,"inactive source");
    }
    for(const [x,y] of source.edges) if(((mask>>x)&1)&&((mask>>y)&1)) {
      need(targetEdges.has(key(map[x],map[y])),"image of an edge");
      checked_edges++;
    }
  }
  for(let v=0;v<16;v++) {
    const rec=reps.templates[0].images.find(x=>x.deleted_vertex===v);
    need(!!rec,"missing deletion");
    check(1023,rec.image,g17,v3,v);
  }
  for(let v=0;v<11;v++) {
    const rec=embeddings.per_deleted_vertex.find(x=>x.deleted===v);
    check(65535,rec.map,v3,v4,v);
  }
  for(const rec of data.g17) check(rec.mask,rec.map,v3,g17,-1);
  for(const rec of data.vega4_outer) {
    need(rec.maps.length===8,"number of exterior deletions");
    for(let d=11;d<19;d++) check(rec.mask,rec.maps[d-11],v3,v4,d);
  }
  const maskSet=rows=>{
    const covered=new Uint8Array(65536);
    for(const {mask} of rows) for(let s=mask;s;s=(s-1)&mask) covered[s]=1;
    return covered;
  };
  const a=maskSet(data.g17),b=maskSet(data.vega4_outer),rest=[];
  let via_g17=0,extra_vega4=0,eligible_total=0,eligible_covered=0;
  for(let mask=1;mask<65536;mask++) {
    const necessary=[[8,9],[11,12],[9,14],[12,15]].every(([i,j])=>!!(mask&((1<<i)|(1<<j))));
    if(a[mask]) via_g17++; else if(b[mask]) extra_vega4++; else rest.push(mask);
    if(necessary) { eligible_total++; if(a[mask]||b[mask]) eligible_covered++; }
  }
  need(rest.join(",")===data.residual.join(","),"residual set");
  need(rest.every(m=>(m&0x3f00)===0x3f00),"all surviving masks include the outside six-cycle");
  return {g17_maps:data.g17.length,outer_families:data.vega4_outer.length,checked_edges,via_g17,extra_vega4,all_covered:via_g17+extra_vega4,all_nonempty:65535,eligible_covered,eligible_total,uncovered:rest.length};
}
const result=audit(read('./original-support-deletions.json'),read('./both-representatives.json'),read('./vega3-into-vega4.json'));
const expected=read('./original-support-deletions-replay.json');
for(const [key,value] of Object.entries(expected)) if(result[key]!==value) throw Error(key);
console.log(JSON.stringify(result));
