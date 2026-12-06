/** Keep all positive-length edge contacts of an actual rectangle dissection.
 * Translating each oblong label by t adds t to its oriented width and height.
 * Every connected line displacement is then fixed by integer differences of 1.
 * Validate each resulting square independently, allowing point contacts to split.
 */
export function translateFrame(width,height,tiles,cap=320) {
 const parent=[],edges=[],L=[],R=[],B=[],T=[];
 function edge(axis,c,a,b){const id=edges.length;edges.push([axis,c,a,b]);parent.push(id);return id;}
 function root(i){while(parent[i]!==i){parent[i]=parent[parent[i]];i=parent[i];}return i;}
 function union(a,b){const x=root(a),y=root(b);if(x!==y)parent[y]=x;}
 for(const [k,x,y,w,h] of tiles){
   if(Math.min(w,h)!==k||Math.max(w,h)!==k+1||x<0||y<0||x+w>width||y+h>height)throw Error("Invalid source geometry");
   L.push(edge(0,x,y,y+h));R.push(edge(0,x+w,y,y+h));B.push(edge(1,y,x,x+w));T.push(edge(1,y+h,x,x+w));
 }
 for(let i=0;i<edges.length;i++)for(let j=0;j<i;j++){
   const [a,c,lo,hi]=edges[i],[b,d,low,high]=edges[j];
   if(a===b&&c===d&&(c===0||c===(a?height:width)||Math.max(lo,low)<Math.min(hi,high)))union(i,j);
 }
 const graph=edges.map(()=>[]);
 function diff(i,j){i=root(i);j=root(j);graph[i].push([j,1]);graph[j].push([i,-1]);}
 for(let i=0;i<tiles.length;i++){diff(L[i],R[i]);diff(B[i],T[i]);}
 const line=(axis,c)=>root(edges.findIndex(r=>r[0]===axis&&r[1]===c));
 const dist=Array(edges.length).fill(null),queue=[line(0,0),line(1,0)];
 for(const i of queue)dist[i]=0;
 for(let i=0;i<queue.length;i++)for(const [j,a] of graph[queue[i]]){
   const v=dist[queue[i]]+a;if(dist[j]===null){dist[j]=v;queue.push(j);}else if(dist[j]!==v)return {status:"incompatible-line-counts"};
 }
 const u=dist[line(0,width)],v=dist[line(1,height)];
 if(edges.some((_,i)=>dist[root(i)]===null))throw Error("Disconnected source line");
 let t;
 if(u!==v)t=(height-width)/(u-v);
 else if(width===height){
   const A=tiles.length-u*u,C=tiles.reduce((s,r)=>s+r[3]+r[4],0)-2*width*u;
   if(!A)return {status:C?"only-original":"constant-area"};
   t=-C/A;
 }else return {status:"parallel-frames"};
 if(!Number.isInteger(t)||!t)return {status:"no-nonzero-integral-translation"};
 const side=width+u*t;
 if(side<=0||side!==height+v*t)return {status:"invalid-side"};
 const out=[],rows=Array(side).fill(0n);let mask=0n;
 for(let i=0;i<tiles.length;i++){
   const [k,X,Y,w,h]=tiles[i],j=k+t,x=X+t*dist[root(L[i])],y=Y+t*dist[root(B[i])],a=w+t,b=h+t;
   if(j<1||j>cap||x<0||y<0||x+a>side||y+b>side)return {status:"outside-label-or-frame-bounds"};
   const m=1n<<BigInt(j-1);if(mask&m)throw Error("Duplicate labels");mask|=m;
   const strip=((1n<<BigInt(a))-1n)<<BigInt(x);
   for(let row=y;row<y+b;row++){if(rows[row]&strip)return {status:"overlap"};rows[row]|=strip;}
   out.push([j,x,y,a,b]);
 }
 const full=(1n<<BigInt(side))-1n;
 if(rows.some(r=>r!==full))return {status:"gap"};
 return {status:"witness",shift:t,side,mask:mask.toString(16),tiles:out};
}
