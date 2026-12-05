import {Buffer} from 'node:buffer';
if(typeof Uint8Array.fromBase64 !== 'function'){
  Object.defineProperty(Uint8Array,'fromBase64',{value: text=>new Uint8Array(Buffer.from(text,'base64'))});
}
if(typeof Uint8Array.prototype.toBase64 !== 'function'){
  Object.defineProperty(Uint8Array.prototype,'toBase64',{value:function(){
    return Buffer.from(this.buffer,this.byteOffset,this.byteLength).toString('base64');
  }});
}
