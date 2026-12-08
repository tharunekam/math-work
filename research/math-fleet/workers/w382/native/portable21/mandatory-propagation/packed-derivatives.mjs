function generatedCapacity(n) {
 const size=2**n, top=(1n<<BigInt(size))-1n, columns=[];
 for(let j=0;j<n;j++){
   let pos=2**j, c=((1n<<BigInt(pos))-1n)<<BigInt(pos);
   for(let w=2*pos;w<size;w*=2)c|=c<<BigInt(w);
   columns.push(c);
 }
 let blocked=0n;
 for(let d=1;3*d<n;d++)for(let a=0;a+3*d<n;a++)
   blocked|=columns[a]&columns[a+d]&columns[a+2*d]&columns[a+3*d];
 const free=top^blocked, counts=[];
 for(let j=0;j<n;j++){
   let carry=columns[j];
   for(let i=0;carry!==0n;i++){
     const old=counts[i]??0n;counts[i]=old^carry;carry&=old;
   }
 }
 const threshold=[],exactBits=[0n,0n,0n,0n],histogram=[],written=[0n,0n,0n,0n];
 let previous=top;
 for(let k=0;k<=15;k++){
   let truth=free;
   for(let i=0;i<counts.length;i++)truth&=((k>>>i)&1)?counts[i]:(top^counts[i]);
   for(let i=0;i<n;i++)truth|=(truth<<BigInt(2**i))&columns[i];
   threshold.push(truth);
   if(k&&k<=14)for(let b=0;b<4;b++)written[b]=((k>>>b)&1)?written[b]|truth:written[b]^(written[b]&truth);
   if(k){
     const cap=previous^truth;
     if((truth&previous)!==truth)throw Error("Broken threshold nesting");
     for(let i=0;i<4;i++)if(((k-1)>>>i)&1)exactBits[i]|=cap;
   }
   previous=truth;
 }
 if(previous!==0n||threshold[0]!==top)throw Error("Capacity range mismatch");
 for(let b=0;b<4;b++)if(written[b]!==exactBits[b])throw Error("Inconsistent written plane");
 const pages=[];
 function split(depth,p){
   if(!depth){pages.push(p);return;}
   const stride=BigInt(1024*2**(depth-1)),mask=(1n<<stride)-1n;
   split(depth-1,p.map(x=>x&mask));split(depth-1,p.map(x=>x>>stride));
 }
 split(13,written);
 if(pages.length!==8192)throw Error("Physical page coverage");
 const raws=pages.map(p=>p.map(v=>v.toString(16).padStart(256,'0')));
 const octets=exactBits.map(w=>w.toString(16).padStart(size/4,"0"));
 const capacity=new Uint8Array(size);
 for(let q=0;q<size/4;q++){
   const ds=octets.map(s=>parseInt(s[s.length-1-q],16));
   const paged=raws[q>>>8].map(s=>parseInt(s[255-(q&255)],16));
   if(ds.some((v,b)=>v!==paged[b]))throw Error("Physical page transposition at "+q);
   for(let b=0;b<4;b++){
     const a=((ds[0]>>>b)&1)|(((ds[1]>>>b)&1)<<1)|(((ds[2]>>>b)&1)<<2)|(((ds[3]>>>b)&1)<<3);
     capacity[4*q+b]=a;histogram[a]=(histogram[a]??0)+1;
   }
 }
 return {capacity,histogram,columns,lowPlane:written[0],scores:written};
}
function derivativeMasks(columns,lowPlane,cap){
 const rows=new Uint32Array(cap.length);let marked=0;
 for(let j=0;j<columns.length;j++){
  const bit=1<<j,plane=columns[j]&(lowPlane^(lowPlane<<BigInt(bit))),hex=plane.toString(16);
  for(let q=0;q<hex.length;q++){
   const code=hex.charCodeAt(hex.length-1-q),v=code>64?code-87:code-48;
   if(v&1)rows[4*q]|=bit;if(v&2)rows[4*q+1]|=bit;if(v&4)rows[4*q+2]|=bit;if(v&8)rows[4*q+3]|=bit;
  }
 }
 const histogram=Array(columns.length+1).fill(0);
 for(let w=0;w<rows.length;w++){
   let c=0,remaining=w,must=0;
   while(remaining){const b=remaining&-remaining;remaining^=b;const drop=cap[w]-cap[w^b];
     if(drop!==0&&drop!==1)throw Error("Nonunit deletion at "+[w,b]);
     if(drop){must|=b;c++;}}
   if(must!==rows[w])throw Error("Derivative or packing disagreement: "+w);
   histogram[c]++;marked+=c;
 }
 return {rows,histogram,marked};
}
function packedDerivative(columns,scores,expected) {
 const rows=new Uint32Array(expected.length);
 for(let group=0;group<6;group++){
   const planes=[];
   for(let k=0;k<4;k++){
     const j=4*group+k;
     if(j===23){planes.push(0n);continue;}
     const delta=BigInt(2**j); let lt=0n;
     for(const current of scores){
       const diff=current^(current<<delta);
       lt=(lt^(lt&diff))|(current&diff);
     }
     planes.push(columns[j]&lt);
   }
   const pages=[];
   function divide(depth,p){
     if(depth===0){pages.push(p);return;}
     const stride=BigInt(1024*2**(depth-1)),mask=(1n<<stride)-1n;
     divide(depth-1,p.map(v=>v&mask));divide(depth-1,p.map(v=>v>>stride));
   }
   divide(13,planes);
   if(pages.length!==8192)throw Error("Derivative page count");
   for(let page=0;page<pages.length;page++){
     const blocks=pages[page].map(v=>v.toString(16).padStart(256,"0"));
     for(let n=0;n<256;n++){
       const d=blocks.map(v=>parseInt(v[255-n],16));
       for(let b=0;b<4;b++){
         const nibble=((d[0]>>>b)&1)|(((d[1]>>>b)&1)<<1)|(((d[2]>>>b)&1)<<2)|(((d[3]>>>b)&1)<<3);
         rows[1024*page+4*n+b]|=nibble<<(4*group);
       }
     }
   }
 }
 for(let w=0;w<rows.length;w++)if(rows[w]!==expected[w])throw Error("Packed derivative disagreement "+w);
 return {groups:6,pages_per_group:8192,physical_words_per_page:1024,planes_per_page:4,compared_words:rows.length,disagreements:0};
}
const v=generatedCapacity(23),physical=derivativeMasks(v.columns,v.lowPlane,v.capacity);
console.log(JSON.stringify(packedDerivative(v.columns,v.scores,physical.rows),null,2));
