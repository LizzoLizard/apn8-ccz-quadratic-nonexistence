#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
static int pr[10][2];
static int congr(int m, const int G[5]){ // (G^T A G)_{pq} = A(G e_p, G e_q) ; G[p] = image of e_p (5-bit)
  int A[5]={0}; for(int t=0;t<10;t++) if(m>>t&1){A[pr[t][0]]|=1<<pr[t][1]; A[pr[t][1]]|=1<<pr[t][0];}
  int out=0; for(int t=0;t<10;t++){ int p=pr[t][0],q=pr[t][1]; int Ap=0; for(int i=0;i<5;i++) if(G[p]>>i&1) Ap^=A[i]; if(__builtin_parity(Ap&G[q])) out|=1<<t; } return out; }
typedef struct {uint64_t w[16];} Set;
int cmp(const void*a,const void*b){return memcmp(a,b,sizeof(Set));}
int main(){ int k=0; for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){pr[k][0]=i;pr[k][1]=j;k++;}
  int VB[5]={0x001,0x002,0x004,0x008,0x0c0};
  Set *orb=malloc(sizeof(Set)*10000000UL); long n=0; long stab=0;
  Set base; memset(&base,0,sizeof base); for(int s=0;s<32;s++){int x=0; for(int i=0;i<5;i++) if(s>>i&1) x^=VB[i]; base.w[x>>6]|=1ULL<<(x&63);}
  for(long g=0; g<(1L<<25); g++){ int G[5]; for(int i=0;i<5;i++) G[i]=(g>>(5*i))&31;
    int pv[5]={0},r=0; for(int i=0;i<5;i++){int v=G[i]; while(v){int b=31-__builtin_clz(v); if(pv[b]) v^=pv[b]; else {pv[b]=v;r++;break;}}} if(r<5) continue;
    Set S; memset(&S,0,sizeof S); for(int s=0;s<32;s++){int x=0; for(int i=0;i<5;i++) if(s>>i&1) x^=VB[i]; int y=congr(x,G); S.w[y>>6]|=1ULL<<(y&63);}
    if(!memcmp(&S,&base,sizeof S)) stab++;
    orb[n++]=S; }
  qsort(orb,n,sizeof(Set),cmp); long u=0; for(long i=0;i<n;i++) if(i==0||memcmp(&orb[i],&orb[i-1],sizeof(Set))) u++;
  printf("|GL5|=%ld  |Stab(V_B)|=%ld  orbit size=%ld\n", n, stab, u);
}
