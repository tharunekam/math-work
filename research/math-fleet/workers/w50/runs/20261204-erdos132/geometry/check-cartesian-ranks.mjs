// Exact checks of the upper-rank bounds for finite Cartesian products and subsets.
function inspect(points, full, totals) {
  const columns = [...new Set(points.map(p => p[0]))].sort((a,b) => a-b);
  const rows = [...new Set(points.map(p => p[1]))].sort((a,b) => a-b);
  const rowCounts = new Map(), columnCounts = new Map(), counts = new Map();
  for (const [x,y] of points) {
    rowCounts.set(y,(rowCounts.get(y) || 0)+1);
    columnCounts.set(x,(columnCounts.get(x) || 0)+1);
  }
  const u = Math.max(0,...rows.map(y=>columns.length-rowCounts.get(y)));
  const v = Math.max(0,...columns.map(x=>rows.length-columnCounts.get(x)));
  const gaps = Math.max(u,v);
  const edges = [];
  for (let a=0; a<points.length; a++) for (let b=a+1; b<points.length; b++) {
    const [x,y] = points[a], [u,v] = points[b];
    const d = (x-u)**2 + (y-v)**2;
    counts.set(d,(counts.get(d)||0)+1);
    edges.push([d,
      columns.indexOf(Math.min(x,u)), columns.length-1-columns.indexOf(Math.max(x,u)),
      rows.indexOf(Math.min(y,v)), rows.length-1-rows.indexOf(Math.max(y,v))]);
  }
  const ds = [...counts.keys()].sort((a,b)=>b-a);
  const ranks = new Map(ds.map((d,i)=>[d,i]));
  for (const [d,a,b,c,e] of edges) {
    const j = ranks.get(d);
    if (Math.max(a,b,c,e)>j+gaps) throw Error('Missing row or column extremum');
    const trimmed = Math.max(0,a-u)+Math.max(0,b-u)+Math.max(0,c-v)+Math.max(0,e-v);
    if (trimmed>j) throw Error('Four-coordinate monotone chain');
  }
  ds.forEach((d,j)=>{
    const m=counts.get(d);
    if (m>2*(j+u+1)*(j+v+1)*Math.min(j+u+1,j+v+1)) throw Error('Anisotropic vacancy bound');
    const t=gaps+1;
    if (3*m>6*t**3+18*t*t*j+9*t*j*(j-1)+j*(j-1)*(j-2)) throw Error('Joint deficit bound');
    if (full && 3*m>(j+1)*(j+2)*(j+3)) throw Error('Full product bound');
    if (full && j===1 && m===8) totals.attainSecond++;
    totals.distanceClasses++;
  });
  if (full && points.length>=8 && (ds.length<2 || counts.get(ds[1])>points.length))
    throw Error('Second-largest distance');
  totals.configurations++;
  totals.edges+=edges.length;
}
function run() {
  const totals={full:{configurations:0,edges:0,distanceClasses:0,attainSecond:0},
    subsets:{configurations:0,edges:0,distanceClasses:0,attainSecond:0}};
  const sequences=[];
  for(let mask=0;mask<32;mask++) sequences.push([0,...Array.from({length:5},(_,i)=>i+1)
    .filter(v=>mask & (1<<(v-1)))]);
  for(const X of sequences) for(const Y of sequences) {
    const pts=X.flatMap(x=>Y.map(y=>[x,y]));
    inspect(pts,true,totals.full);
  }
  for(const [X,Y] of [
    [[0,1,2,3],[0,1,2,3]], [[0,1,3,8],[0,2,3,9]],
    [[-4,-1,1,4],[0,1,4,6]], [[0,1,5,11],[0,3,7,8]]]) {
    const ambient=X.flatMap(x=>Y.map(y=>[x,y]));
    for(let mask=1;mask<(1<<ambient.length);mask++) {
      const pts=ambient.filter((_,i)=>mask & (1<<i));
      inspect(pts,false,totals.subsets);
    }
  }
  return totals;
}

function largeCases() {
  const specs = [
    {w:19,h:21,gaps:1,shape:"square"},
    {w:27,h:27,gaps:2,shape:"square"},
    {w:24,h:24,gaps:3,shape:"irregular"},
    {w:31,h:31,gaps:1,shape:"irregular"},
    {w:9,h:57,gaps:1,shape:"staggered"},
  ];
  const results=[];
  for(const spec of specs) {
    const {w,h,gaps,shape}=spec;
    const X=Array.from({length:w},(_,i)=>shape==="square"?i:shape==="irregular"?i*i+3*i:i*i+1);
    const Y=Array.from({length:h},(_,i)=>shape==="square"?i:shape==="irregular"?2*i*i+i:3*i);
    const pts=[];
    for(let a=0;a<w;a++) for(let b=0;b<h;b++)
      if((a+b)%Math.max(w,h)>=gaps) pts.push([a,b]);
    const xx=new Map(X.map((_,i)=>[i,0])), yy=new Map(Y.map((_,i)=>[i,0]));
    for(const [a,b] of pts){xx.set(a,xx.get(a)+1);yy.set(b,yy.get(b)+1)}
    const u=w-Math.min(...yy.values()),v=h-Math.min(...xx.values()),hole=Math.max(u,v);
    const D=new Map();const n=pts.length;
    function traverse(f) {
      for(let i=0;i<n;i++) for(let t=i+1;t<n;t++) {
        const [a,b]=pts[i],[c,e]=pts[t];
        const d=(X[a]-X[c])**2+(Y[b]-Y[e])**2;
        f(d,Math.min(a,c),w-1-Math.max(a,c),Math.min(b,e),h-1-Math.max(b,e));
      }
    }
    traverse(d=>D.set(d,(D.get(d)||0)+1));
    const sorted=[...D.keys()].sort((a,b)=>b-a);
    const ranks=new Map(sorted.map((d,i)=>[d,i]));
    traverse((d,a,b,c,e)=>{
      const trimmed=Math.max(0,a-u)+Math.max(0,b-u)+Math.max(0,c-v)+Math.max(0,e-v);
      if(trimmed>ranks.get(d)) throw Error("joint rank");
    });
    for(const [j,d] of sorted.entries()) {
      const L=hole+1, occ=D.get(d);
      if(3*occ>6*L**3+18*L*L*j+9*L*j*(j-1)+j*(j-1)*(j-2))
        throw Error("diagonal count");
      if(occ>2*(j+u+1)*(j+v+1)*Math.min(j+u+1,j+v+1))
        throw Error("asymmetric count");
    }
    let k=0;
    while(k<sorted.length && 2*(k+1+hole)**3<=n) k++;
    if(sorted.slice(0,k).some(d=>D.get(d)>n)) throw Error("rare threshold");
    results.push({...spec,n,u,v,distinct:D.size,rare:sorted.filter(d=>D.get(d)<=n).length,
      allPairs:n*(n-1)/2,guaranteedTop:k,topMultiplicities:sorted.slice(0,k).map(d=>D.get(d))});
  }
  return results;
}

function densityExamples() {
  const out=[];
  for(const m of [24,48,96,192,384,768,1536]) {
    const D=new Set();let previous=0;
    for(let w=1;w<=m;w++) {
      for(let b=0;b<m;b++) {const sq=(w-1)**2+b*b;if(sq) D.add(sq)}
      if(2*D.size<=w*m) {
        let k=0;while ((k+1)*(k+2)*(k+3)<=3*w*m) k++;
        out.push({height:m,width:w,sites:w*m,distances:D.size,
          previousDistances:previous,guaranteedRare:k});
        break;
      }
      previous=D.size;
    }
  }
  return out;
}

function histogramForRectangle(w,h,guaranteed) {
  let hist=new Float64Array((w-1)**2+(h-1)**2+1);
  for(let dx=0;dx<w;dx++) for(let dy=0;dy<h;dy++) {
    if(dx===0 && dy===0) continue;
    hist[dx*dx+dy*dy]+=(dx>0 && dy>0 ? 2 : 1)*(w-dx)*(h-dy);
  }
  const n=w*h;
  let total=0,s=0,rare=0,topMaximum=0,maximum=0;
  for(let d=hist.length-1;d>0;d--) {
    const m=hist[d];if(m===0)continue;
    if(s<guaranteed)topMaximum=Math.max(topMaximum,m);
    maximum=Math.max(maximum,m);s++;total+=m;if(m<=n) rare++;
  }
  if(total!==n*(n-1)/2 || topMaximum>n) throw Error("rectangle multiplicity mismatch");
  return {distinct:s,rare,maximum,topMaximum,unorderedPairs:total};
}

const rectangles = densityExamples().map(x=>({...x,...histogramForRectangle(x.width,x.height,x.guaranteedRare)}));
const results = {small:run(),incomplete:largeCases(),rectangles};
console.log(JSON.stringify(results,null,2));
