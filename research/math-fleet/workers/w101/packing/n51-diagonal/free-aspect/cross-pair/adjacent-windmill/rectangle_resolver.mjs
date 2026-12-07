/** Resolve atlas entries and all named substitutions directly into coordinates
 * in the canonical short-by-long rectangle, validating every reconstruction. */
export function rectangleResolver({rules,originalSmall,originalFourteen,legacy,geometry}) {
 const ruleMap=new Map(rules.map(([k,h,tiles])=>[k+"/"+h,tiles])), models=new Map();
 function validate(u,v,h,tiles){
   let mask=0n,cells=0;
   for(let i=0;i<tiles.length;i++){
     const [k,x,y,w,z]=tiles[i],b=1n<<BigInt(k-1);
     if(k<1||mask&b||Math.min(w,z)!==k||Math.max(w,z)!==k+1||x<0||y<0||x+w>u||y+z>v)throw Error("Invalid component coordinates");
     mask|=b;cells+=w*z;
     for(let j=0;j<i;j++){const [,X,Y,W,H]=tiles[j];if(x<X+W&&X<x+w&&y<Y+H&&Y<y+z)throw Error("Overlapping component");}
   }if(mask.toString(16)!==h||cells!==u*v)throw Error("Incomplete rectangular donor");
 }
 return function unpack(entry){
   const [u,v,h]=entry;let source,replacements;
   if(Array.isArray(entry[3])){source=entry[3];replacements=entry[4];}
   else if(typeof entry[3]==="string"){source=[entry[4][2],...entry[4].slice(3)];replacements=entry[5];}
   else {source=entry.slice(2);replacements=[];}
   const [root,kind,i,j,gray,scale]=source;let tiles;
   if(kind===0||kind===4){
     const tag=kind+"/"+i+"/"+j;
     if(!models.has(tag))models.set(tag,geometry.model(geometry.decodeRectangle((kind===0?originalSmall:originalFourteen)[i]),j));
     const box=geometry.materialize(models.get(tag),gray,scale,320);
     tiles=box.rects;
   }else if(kind===1){const box=legacy[i][j];tiles=box.width<=box.height?box.tiles:box.tiles.map(([k,x,y,w,z])=>[k,y,x,z,w]);}
   else if(kind===2)tiles=[[i,0,0,i,i+1]];
   else if(kind===3)tiles=[[i,0,0,i+1,i],[i+1,0,i,i+1,i+2]];
   else throw Error("Unknown donor origin "+kind);
   validate(u,v,root,tiles);
   for(const [k,m] of replacements){
     const old=tiles.find(row=>row[0]===k),sub=ruleMap.get(k+"/"+m);
     if(!old||!sub)throw Error("Unresolved rectangle replacement");
     const [,x,y,w]=old;
     tiles=tiles.filter(t=>t!==old).concat(sub.map(([j,a,b,c,d])=>
        w===k?[j,x+a,y+b,c,d]:[j,x+b,y+a,d,c]));
   }
   validate(u,v,h,tiles);return tiles;
 };
}
