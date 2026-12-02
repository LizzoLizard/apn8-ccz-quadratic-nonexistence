// (4,4,0) branch split: A: W (4D) -> Alt4(F2) linear. Necessary: injective choice y_f in rad(A(f))\0 over f in W\0.
// Classify the image of every passing map.
#include <stdio.h>
#include <stdint.h>
static const int PR4[6][2]={{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
static uint16_t rad[64]; // bitmask over y=1..15 of radical
static int mt[16], vis[16], stamp; static uint16_t adj[16];
static int aug(int f){ uint16_t m=adj[f]; while(m){int y=__builtin_ctz(m); m&=m-1; if(vis[y]==stamp) continue; vis[y]=stamp; if(mt[y]<0||aug(mt[y])){mt[y]=f;return 1;}} return 0;}
int main(){
  for(int s=0;s<64;s++){ uint8_t M[4]={0}; for(int k=0;k<6;k++) if(s>>k&1){M[PR4[k][0]]|=1<<PR4[k][1]; M[PR4[k][1]]|=1<<PR4[k][0];}
    uint16_t r=0; for(int y=1;y<16;y++){int z=1; for(int i=0;i<4;i++) if(__builtin_parity(M[i]&y)) z=0; if(z) r|=1<<y;} rad[s]=r; }
  long pass=0, byimg[64*1]={0}; long dimcnt[7]={0}; long latin3=0, other=0;
  static long seenimg[1L<<16]; // not used
  for(uint32_t m=0;m<(1u<<24);m++){ int b[4]={m&63,(m>>6)&63,(m>>12)&63,(m>>18)&63}; int v[16]; v[0]=0;
    for(int f=1;f<16;f++){int x=0; for(int i=0;i<4;i++) if(f>>i&1) x^=b[i]; v[f]=x; adj[f]=rad[x]&0xfffe;}
    for(int y=0;y<16;y++) mt[y]=-1; int ok=1; for(int f=1;f<16&&ok;f++){stamp++; if(!aug(f)) ok=0;}
    if(!ok) continue; pass++;
    // image span
    uint64_t img=0; for(int f=0;f<16;f++) img|=1ULL<<v[f]; int sz=__builtin_popcountll(img); int d=0; while((1<<d)<sz) d++; dimcnt[d]++;
    if(d==3){ // latin: common radical vector
      uint16_t common=0xfffe; for(int f=1;f<16;f++) if(v[f]) common&=rad[v[f]]; if(common) latin3++; else other++; }
    else if(d!=0) other++;
  }
  printf("passing maps: %ld\n",pass); for(int d=0;d<7;d++) if(dimcnt[d]) printf("  image dim %d: %ld\n",d,dimcnt[d]);
  printf("  dim3 with common radical (Alt3 type): %ld | any other nonzero image: %ld\n",latin3,other);
}
