// One Image: The Cat Is Innocent
// A prim orange cat, halo and all, sits beside a tipped blue paint can.
// A trail of huge blue pawprints leads straight to its one blue paw.
// Pure TypeScript rasterizer + PNG encoder; no dependencies.
import { deflateSync } from "node:zlib";
import { mkdirSync, writeFileSync } from "node:fs";
import { dirname } from "node:path";

const W = 1024;
const H = 1024;
type RGB = [number, number, number];
const px = new Uint8Array(W * H * 3);

function set(x: number, y: number, c: RGB): void {
  if (x < 0 || y < 0 || x >= W || y >= H) return;
  const i = (y * W + x) * 3;
  px[i] = c[0]; px[i + 1] = c[1]; px[i + 2] = c[2];
}
function fillAll(c: RGB): void {
  for (let i = 0; i < W * H; i++) { px[i * 3] = c[0]; px[i * 3 + 1] = c[1]; px[i * 3 + 2] = c[2]; }
}
function rect(x0: number, y0: number, x1: number, y1: number, c: RGB): void {
  for (let y = Math.max(0, y0 | 0); y < Math.min(H, y1 | 0); y++)
    for (let x = Math.max(0, x0 | 0); x < Math.min(W, x1 | 0); x++) set(x, y, c);
}
function ellipse(cx: number, cy: number, rx: number, ry: number, c: RGB, rot = 0): void {
  const cos = Math.cos(rot), sin = Math.sin(rot);
  const R = Math.max(rx, ry) + 2;
  for (let y = Math.floor(cy - R); y <= cy + R; y++)
    for (let x = Math.floor(cx - R); x <= cx + R; x++) {
      const dx = x - cx, dy = y - cy;
      const u = (dx * cos + dy * sin) / rx, v = (-dx * sin + dy * cos) / ry;
      if (u * u + v * v <= 1) set(x, y, c);
    }
}
// Thick ellipse outline (for halo, closed eyes via arc below, can rim).
function ellipseRing(cx: number, cy: number, rx: number, ry: number, thick: number, c: RGB, a0 = 0, a1 = Math.PI * 2): void {
  const R = Math.max(rx, ry) + thick + 2;
  for (let y = Math.floor(cy - R); y <= cy + R; y++)
    for (let x = Math.floor(cx - R); x <= cx + R; x++) {
      const dx = x - cx, dy = y - cy;
      const u = dx / rx, v = dy / ry;
      const d = Math.sqrt(u * u + v * v);
      let ang = Math.atan2(dy / ry, dx / rx); if (ang < 0) ang += Math.PI * 2;
      const inArc = a0 <= a1 ? (ang >= a0 && ang <= a1) : (ang >= a0 || ang <= a1);
      if (inArc && Math.abs(d - 1) * Math.min(rx, ry) <= thick / 2) set(x, y, c);
    }
}
function polygon(pts: [number, number][], c: RGB): void {
  let minX = 1e9, maxX = -1e9, minY = 1e9, maxY = -1e9;
  for (const [x, y] of pts) { minX = Math.min(minX, x); maxX = Math.max(maxX, x); minY = Math.min(minY, y); maxY = Math.max(maxY, y); }
  for (let y = Math.floor(minY); y <= maxY; y++)
    for (let x = Math.floor(minX); x <= maxX; x++) {
      let inside = false;
      for (let i = 0, j = pts.length - 1; i < pts.length; j = i++) {
        const [xi, yi] = pts[i], [xj, yj] = pts[j];
        if ((yi > y) !== (yj > y) && x < ((xj - xi) * (y - yi)) / (yj - yi) + xi) inside = !inside;
      }
      if (inside) set(x, y, c);
    }
}
function line(x0: number, y0: number, x1: number, y1: number, thick: number, c: RGB): void {
  const minX = Math.min(x0, x1) - thick, maxX = Math.max(x0, x1) + thick;
  const minY = Math.min(y0, y1) - thick, maxY = Math.max(y0, y1) + thick;
  const dx = x1 - x0, dy = y1 - y0, len2 = dx * dx + dy * dy || 1;
  for (let y = Math.floor(minY); y <= maxY; y++)
    for (let x = Math.floor(minX); x <= maxX; x++) {
      let t = ((x - x0) * dx + (y - y0) * dy) / len2; t = Math.max(0, Math.min(1, t));
      const ex = x - (x0 + t * dx), ey = y - (y0 + t * dy);
      if (ex * ex + ey * ey <= (thick / 2) * (thick / 2)) set(x, y, c);
    }
}
// Outlined ellipse: dark rim first, fill inside.
function oEllipse(cx: number, cy: number, rx: number, ry: number, fill: RGB, ink: RGB, rot = 0, rim = 9): void {
  ellipse(cx, cy, rx + rim, ry + rim, ink, rot);
  ellipse(cx, cy, rx, ry, fill, rot);
}
function oPolygon(pts: [number, number][], fill: RGB, ink: RGB, rim = 9): void {
  // Grow polygon away from its centroid for a bold outline.
  let cx = 0, cy = 0; for (const [x, y] of pts) { cx += x; cy += y; } cx /= pts.length; cy /= pts.length;
  const grown = pts.map(([x, y]): [number, number] => {
    const dx = x - cx, dy = y - cy, d = Math.hypot(dx, dy) || 1;
    return [x + (dx / d) * rim, y + (dy / d) * rim];
  });
  polygon(grown, ink); polygon(pts, fill);
}

// --- PNG encoder ---
const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) { let c = n; for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1; t[n] = c; }
  return t;
})();
function crc32(buf: Uint8Array): number {
  let c = 0xffffffff;
  for (let i = 0; i < buf.length; i++) c = CRC_TABLE[(c ^ buf[i]) & 0xff] ^ (c >>> 8);
  return (c ^ 0xffffffff) >>> 0;
}
function chunk(type: string, data: Uint8Array): Buffer {
  const len = Buffer.alloc(4); len.writeUInt32BE(data.length);
  const body = Buffer.concat([Buffer.from(type, "ascii"), Buffer.from(data)]);
  const crc = Buffer.alloc(4); crc.writeUInt32BE(crc32(body));
  return Buffer.concat([len, body, crc]);
}
function encodePng(): Buffer {
  const ihdr = Buffer.alloc(13);
  ihdr.writeUInt32BE(W, 0); ihdr.writeUInt32BE(H, 4);
  ihdr[8] = 8; ihdr[9] = 2; // 8-bit truecolor
  const raw = Buffer.alloc(H * (1 + W * 3));
  for (let y = 0; y < H; y++) {
    raw[y * (1 + W * 3)] = 0;
    Buffer.from(px.buffer, y * W * 3, W * 3).copy(raw, y * (1 + W * 3) + 1);
  }
  return Buffer.concat([
    Buffer.from([137, 80, 78, 71, 13, 10, 26, 10]),
    chunk("IHDR", ihdr),
    chunk("IDAT", deflateSync(raw, { level: 9 })),
    chunk("IEND", new Uint8Array(0)),
  ]);
}

// --- Scene ---
const INK: RGB = [58, 36, 24];
const ORANGE: RGB = [244, 141, 42];
const ORANGE_D: RGB = [198, 96, 22];
const CREAM: RGB = [255, 243, 214];
const WHITE: RGB = [255, 252, 245];
const BLUE: RGB = [0, 110, 255];
const BLUE_D: RGB = [0, 72, 190];
const GOLD: RGB = [255, 196, 0];
const PINK: RGB = [255, 150, 150];

function pawprint(cx: number, cy: number, s: number, rot: number): void {
  const cos = Math.cos(rot), sin = Math.sin(rot);
  const at = (u: number, v: number): [number, number] => [cx + u * cos - v * sin, cy + u * sin + v * cos];
  // Four toes in an arc above the pad.
  for (const [u, v] of [[-46, -34], [-16, -50], [16, -50], [46, -34]] as [number, number][]) {
    const [x, y] = at(u * s, v * s);
    ellipse(x, y, 16 * s, 21 * s, BLUE, rot);
  }
  ellipse(cx, cy, 40 * s, 30 * s, BLUE, rot);
}

function draw(): void {
  // Room: warm wall, wooden floor, baseboard.
  fillAll([247, 231, 196]);
  rect(0, 700, W, H, [216, 172, 118]);
  rect(0, 684, W, 706, [255, 250, 235]);
  line(0, 706, W, 706, 6, [170, 128, 80]);
  for (const y of [780, 860, 945]) line(0, y, W, y, 5, [196, 150, 96]);
  for (const [x, y] of [[180, 740], [520, 820], [860, 740], [300, 905], [760, 905]] as [number, number][])
    line(x, y, x - 30, y + 72, 5, [196, 150, 96]);

  // Soft shadows.
  ellipse(640, 930, 265, 42, [190, 144, 92]);
  ellipse(185, 905, 165, 34, [190, 144, 92]);

  // Spilled paint puddle + splatters.
  ellipse(318, 866, 108, 34, BLUE);
  ellipse(262, 846, 66, 26, BLUE);
  ellipse(382, 884, 52, 20, BLUE_D);
  for (const [x, y, r] of [[250, 800, 13], [300, 770, 9], [455, 830, 11], [215, 905, 10], [480, 915, 8]] as [number, number, number][])
    ellipse(x, y, r, r * 0.7, BLUE);

  // THE clue: huge blue pawprints, can -> cat, ending at the blue paw.
  pawprint(392, 952, 1.05, -0.25);
  pawprint(502, 968, 1.0, 0.2);

  // Tipped-over paint can, mouth facing the puddle.
  oPolygon([[78, 724], [248, 724], [248, 884], [78, 884]], [205, 212, 220], INK, 8);
  rect(78, 772, 248, 836, BLUE); // label band, same blue as the evidence
  rect(78, 772, 248, 788, BLUE_D);
  ellipse(78, 804, 26, 80, [170, 178, 188]); // base
  ellipseRing(78, 804, 26, 80, 8, INK);
  oEllipse(252, 804, 40, 80, BLUE, INK, 0, 8); // open mouth full of blue paint
  ellipse(252, 804, 22, 58, BLUE_D);
  // Paint pouring out of the mouth into the puddle.
  polygon([[262, 838], [300, 838], [330, 884], [275, 884]], BLUE);
  // Lid knocked onto the floor.
  oEllipse(128, 940, 62, 20, [205, 212, 220], INK, -0.08, 7);
  ellipse(128, 938, 40, 11, BLUE);

  // Tail curling round the cat's right side (ink underlay, then orange).
  const tail: [number, number][] = [[815, 855], [895, 835], [922, 755], [900, 680]];
  for (let i = 0; i < tail.length - 1; i++) line(tail[i][0], tail[i][1], tail[i + 1][0], tail[i + 1][1], 64, INK);
  for (let i = 0; i < tail.length - 1; i++) line(tail[i][0], tail[i][1], tail[i + 1][0], tail[i + 1][1], 48, ORANGE);
  line(912, 795, 882, 812, 13, ORANGE_D);
  line(920, 735, 890, 745, 13, ORANGE_D);

  // Body: upright, prim, sitting to attention.
  oEllipse(640, 668, 232, 235, ORANGE, INK, 0, 10);
  oEllipse(458, 805, 88, 96, ORANGE, INK, 0.25, 9); // haunches
  oEllipse(822, 805, 88, 96, ORANGE, INK, -0.25, 9);
  ellipse(640, 665, 112, 185, CREAM); // chest
  // Body stripes.
  for (const [x0, y0, x1, y1] of [[455, 610, 515, 630], [448, 675, 508, 690], [825, 610, 765, 630], [832, 675, 772, 690]] as [number, number, number, number][])
    line(x0, y0, x1, y1, 15, ORANGE_D);

  // Front legs straight down, side by side. Left paw: BLUE. Right: spotless.
  rect(538, 600, 612, 872, ORANGE); rect(668, 600, 742, 872, ORANGE);
  ellipse(575, 604, 37, 30, ORANGE); ellipse(705, 604, 37, 30, ORANGE);
  ellipseRing(575, 604, 37, 30, 8, INK, Math.PI, Math.PI * 2);
  ellipseRing(705, 604, 37, 30, 8, INK, Math.PI, Math.PI * 2);
  line(538, 615, 538, 868, 8, INK); line(612, 615, 612, 868, 8, INK);
  line(668, 615, 668, 868, 8, INK); line(742, 615, 742, 868, 8, INK);
  // The incriminating paw, dipped to the wrist, still dripping.
  oEllipse(575, 872, 62, 44, BLUE, INK, 0, 9);
  ellipse(575, 842, 36, 18, BLUE);
  line(552, 852, 552, 880, 7, BLUE_D); line(598, 852, 598, 880, 7, BLUE_D);
  line(548, 902, 548, 922, 13, BLUE); ellipse(548, 929, 11, 13, BLUE);
  line(602, 902, 602, 918, 11, BLUE); ellipse(602, 924, 9, 11, BLUE);
  // The spotless paw, for contrast.
  oEllipse(705, 872, 62, 44, WHITE, INK, 0, 9);
  line(682, 852, 682, 882, 7, INK); line(728, 852, 728, 882, 7, INK);

  // Ears, then head held high.
  oPolygon([[492, 318], [522, 148], [626, 238]], ORANGE, INK, 10);
  oPolygon([[788, 318], [758, 148], [654, 238]], ORANGE, INK, 10);
  polygon([[518, 288], [538, 188], [598, 248]], PINK);
  polygon([[762, 288], [742, 188], [682, 248]], PINK);
  oEllipse(640, 352, 188, 162, ORANGE, INK, 0, 10);
  ellipse(640, 428, 108, 78, CREAM); // muzzle / chin
  // Forehead stripes.
  for (const [x0, y0, x1, y1] of [[588, 212, 594, 262], [640, 202, 640, 256], [692, 212, 686, 262]] as [number, number, number, number][])
    line(x0, y0, x1, y1, 14, ORANGE_D);
  // Cheek stripes.
  line(468, 372, 522, 384, 12, ORANGE_D); line(812, 372, 758, 384, 12, ORANGE_D);

  // Halo: perfectly innocent, obviously.
  ellipseRing(640, 80, 106, 24, 22, INK);
  ellipseRing(640, 80, 106, 24, 13, GOLD);

  // Face: eyes serenely closed, brows raised, tiny smug mouth. Butter
  // would not melt — the blue paw says otherwise.
  ellipseRing(556, 348, 50, 34, 13, INK, Math.PI, Math.PI * 2); // closed eye arcs
  ellipseRing(724, 348, 50, 34, 13, INK, Math.PI, Math.PI * 2);
  ellipseRing(556, 322, 44, 26, 9, ORANGE_D, Math.PI * 1.15, Math.PI * 1.85); // raised brows
  ellipseRing(724, 322, 44, 26, 9, ORANGE_D, Math.PI * 1.15, Math.PI * 1.85);
  ellipse(512, 420, 34, 20, PINK); ellipse(768, 420, 34, 20, PINK); // blush
  polygon([[622, 398], [658, 398], [640, 420]], [232, 92, 110]); // nose
  ellipseRing(618, 424, 24, 18, 8, INK, 0, Math.PI); // smug little "w" mouth
  ellipseRing(662, 424, 24, 18, 8, INK, 0, Math.PI);
  // Whiskers.
  for (const [x0, y0, x1, y1] of [[540, 408, 428, 388], [542, 432, 436, 440], [740, 408, 852, 388], [738, 432, 844, 440]] as [number, number, number, number][])
    line(x0, y0, x1, y1, 7, INK);
}

draw();
const out = process.env.ENTRY_PNG ?? "/output/entry.png";
mkdirSync(dirname(out), { recursive: true });
writeFileSync(out, encodePng());
