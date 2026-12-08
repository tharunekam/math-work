export function encodePilot(study){
 const bytes=[];function put(x){if(!Number.isSafeInteger(x)||x<0)throw Error('integer');while(x>=128){bytes.push(128+x%128);x=Math.floor(x/128);}bytes.push(x);}
 put(study.rows.length);let last=0;for(const [w,k,a,b] of study.rows){put(w-last);put(k);put(w-a);put(w-b);last=w;}
 put(study.states.length);last=0;for(const [w,rows] of study.states){put(w-last);put(rows.length);for(const [bit,p] of rows){put(bit);put(p);}last=w;}
 return Uint8Array.from(bytes);
}