import fs from 'node:fs'
import { fileURLToPath } from 'node:url'
const output = fileURLToPath(new URL('../assets/', import.meta.url))
fs.mkdirSync(output, { recursive: true })
function write(name, text) {
  fs.writeFileSync(output + name + '.svg', text)
}

// A coastal railway at blue hour. All scenery is drawn in a 1200 × 420 coordinate system.
// A fixed seed keeps the published illustration reproducible without build dependencies.
const round = Math.round
const line = (d, color, width = 1, opacity = 1) =>
  `<path d="${d}" fill="none" stroke="${color}" stroke-width="${width}" opacity="${opacity}"/>`
const shape = (d, color, opacity = 1) => `<path d="${d}" fill="${color}" opacity="${opacity}"/>`
const rect = (x, y, w, h, color, rx = 0) =>
  `<rect x="${x}" y="${y}" width="${w}" height="${h}" rx="${rx}" fill="${color}"/>`
function gradient(id, colors, radial = false, horizontal = false) {
  const tag = radial ? 'radialGradient' : 'linearGradient'
  const dir = radial ? '' : horizontal ? ' x2="100%" y2="0%"' : ' x2="0%" y2="100%"'
  return (
    `<${tag} id="${id}"${dir}>` +
    colors
      .map(
        ([at, color, opacity = 1]) =>
          `<stop offset="${at}%" stop-color="${color}" stop-opacity="${opacity}"/>`,
      )
      .join('') +
    `</${tag}>`
  )
}
function randomSource(initial) {
  let seed = initial
  return (low = 0, high = 1) => {
    seed = (Math.imul(1664525, seed) + 1013904223) >>> 0
    return low + ((high - low) * seed) / 4294967296
  }
}

function atmosphere(night, animate = false) {
  const sky = night
    ? [
        [0, '#040b26'],
        [32, '#0f2764'],
        [56, '#385aaa'],
        [77, '#976cbd'],
        [91, '#ea91b3'],
        [100, '#ffba8f'],
      ]
    : [
        [0, '#0e1751'],
        [26, '#1e428f'],
        [56, '#637bd0'],
        [77, '#d18ac4'],
        [91, '#ffab98'],
        [100, '#ffe7ae'],
      ]
  return `<defs>
    ${gradient('sky', sky)}
    ${gradient(
      'afterglow',
      [
        [0, '#fffbd4'],
        [18, '#ffdda1', 0.95],
        [48, '#ff8c81', 0.53],
        [100, '#fa508e', 0],
      ],
      true,
    )}
    ${gradient(
      'blue',
      [
        [0, '#02cdff', 0.59],
        [100, '#4285ff', 0],
      ],
      true,
    )}
    ${gradient(
      'shade',
      [
        [0, '#09143c', 0.68],
        [48, '#101c52', 0.28],
        [100, '#161959', 0],
      ],
      false,
      true,
    )}
    ${gradient(
      'star',
      [
        [0, 'white'],
        [8, '#acffff', 0.98],
        [25, '#57d7ff', 0.75],
        [100, '#4c85ff', 0],
      ],
      true,
    )}
    ${gradient(
      'trail',
      [
        [0, '#ffffff'],
        [8, '#a5ffff'],
        [40, '#65e0ff', 0.92],
        [100, '#408eff', 0],
      ],
      false,
      true,
    )}
    ${gradient(
      'trailRose',
      [
        [0, '#fff7ef'],
        [21, '#ffa6eb'],
        [93, '#f276ff', 0],
      ],
      false,
      true,
    )}
    ${gradient('ridge', [
      [0, night ? '#283f91' : '#7365ad'],
      [65, night ? '#675aa0' : '#be77a9'],
      [100, night ? '#bc6c9f' : '#f1a296'],
    ])}
    ${gradient(
      'sea',
      night
        ? [
            [0, '#af83b1'],
            [20, '#4f60a1'],
            [62, '#233d78'],
            [100, '#0a1d45'],
          ]
        : [
            [0, '#ffc38f'],
            [13, '#cb94ba'],
            [40, '#797cca'],
            [68, '#355ca4'],
            [100, '#153660'],
          ],
    )}
    ${gradient(
      'warm',
      [
        [0, '#ffe5a0'],
        [25, '#ffad72', 0.6],
        [100, '#ff8166', 0],
      ],
      true,
    )}
    ${gradient('glass', [
      [0, '#f79c68'],
      [35, '#ffe0a0'],
      [100, '#ffbd77'],
    ])}
    <path id="spark" d="M0-10Q.9-1.1 7 0Q.9 1.1 0 10Q-.9 1.1-7 0Q-.9-1.1 0-10" fill="#fffff4"/>
    ${
      animate
        ? `<style>
      @keyframes blink{0%,100%{opacity:1}50%{opacity:.38}}
      @keyframes drift{0%,81%{opacity:0;transform:translate(70px,-32px)}84%{opacity:.9}94%,100%{opacity:0;transform:translate(-103px,47px)}}
      @keyframes crossing{from{transform:translateX(627px)}to{transform:translateX(-1293px)}}
      @keyframes tide{0%,100%{opacity:.65;transform:translateX(-5px)}50%{opacity:1;transform:translateX(5px)}}
      @keyframes glide{0%,100%{transform:translate(18px,-7px)}50%{transform:translate(-16px,6px)}}
      .drift{opacity:0}
      @media (prefers-reduced-motion:no-preference){
        .train{animation:crossing 19.2s linear -6.27s infinite}
        .ripple{animation:tide 3.8s ease-in-out infinite}
        .comet{animation:glide 12s ease-in-out infinite}
        .glint{animation:blink 4s ease-in-out infinite}
        .late{animation:blink 5.6s ease-in-out -3s infinite}
        .drift{animation:drift 11s linear -5s infinite}
      }
    </style>`
        : ''
    }
  </defs>`
}

// Batch tiny stars, window lights and reflections into paths by colour.
function flecks(count, colors, point) {
  const paths = colors.map(() => '')
  for (let i = 0; i < count; i++) {
    const [x, y, w, h] = point(i)
    paths[i % paths.length] += `M${round(x)} ${round(y)}h${w}v${h}h-${w}z`
  }
  return paths.map((d, i) => shape(d, ...colors[i])).join('\n')
}

function sky(rand, night, animate) {
  const field = flecks(
    night ? 530 : 390,
    [
      ['#b9eaff', 0.53],
      ['#e9f8ff', 0.87],
      ['#a9b5ff', 0.57],
      ['#ffffff', 0.32],
    ],
    () => {
      const s = rand() < 0.09 ? 2 : 1
      return [rand(0, 1200), 205 * rand() ** 1.65, s, s]
    },
  )
  const sparkles = [
    [37, 58, 0.68],
    [108, 36, 0.43],
    [223, 34, 0.5],
    [325, 20, 0.47],
    [423, 43, 0.65],
    [609, -23, 0.6],
    [668, 173, 0.38],
    [740, 28, 0.6],
    [942, 64, 0.37],
    [1140, 30, 0.69],
    [1025, 110, 0.54],
    [832, 42, 0.47],
    [804, 171, 0.43],
    [154, 246, 0.56],
    [628, 62, 0.46],
    [485, 203, 0.37],
  ]
  return `${rect(0, 0, 1200, 310, 'url(#sky)')}
    <ellipse cx="852" cy="90" rx="431" ry="213" fill="url(#blue)" opacity=".67"/>
    <ellipse cx="652" cy="291" rx="555" ry="120" fill="url(#afterglow)" opacity="${night ? 0.66 : 1}"/>
    ${rect(0, -420, 825, 728, 'url(#shade)')}
    ${field}
    ${sparkles.map(([x, y, s], i) => `<use href="#spark" transform="translate(${x} ${y}) scale(${s})" class="${i % 2 ? 'glint' : 'late'}"/>`).join('\n')}
    ${animate ? '<g class="drift">' + shape('M532 80l135-63-119 59z', 'url(#trail)') + '</g>' : ''}`
}

// Irregular banks of cloud with a sunlit lower edge.
function clouds(night) {
  const blue = night ? '#27255e' : '#534589'
  const violet = night ? '#53488c' : '#9968a9'
  const pink = night ? '#bb669e' : '#ff9395'
  const light = night ? '#f29da5' : '#ffdaaa'
  const bank =
    'M0 49Q11 45 24 46Q40 33 60 38Q81 41 96 33Q103 21 123 25C129 16 143 17 150 17C160 2 183-4 194 2Q217-4 226 12Q238 5 246 9Q255-7 267-4Q285-29 300-7L300 48Q241 48 218 45Q146 53 108 49Q54 53 0 49Z'
  const cluster = (x, y, w, h, color, rim, shade) => `<g transform="translate(${x} ${y}) scale(${w} ${h})">
    ${shape(bank, color)}
    ${shape('M0 49L68 44L84 45L167 37L126 45L189 43L232 36L205 42L272 39C208 51 151 46 118 50Z', rim, 0.85)}
    ${shape('M113 30Q123 23 139 28Q162 12 179 22Q203 7 225 21Q243 17 271 25Q227 26 206 31L177 32L203 28L149 31Z', shade, 0.6)}
    ${shape('M44 55L126 52L107 55L21 57ZM159 53L233 48L219 51Z', rim, 0.8)}
  </g>`
  return (
    cluster(955, 98, 1.03, 0.96, blue, violet, '#423379') +
    cluster(812, 161, 1.53, 0.67, violet, pink, blue) +
    cluster(1014, 164, 0.75, 0.82, blue, pink, violet) +
    cluster(960, 200, 1.09, 0.5, violet, light, blue) +
    cluster(121, 166, -0.88, 1.26, blue, pink, violet) +
    cluster(361, 203, -1.25, 0.79, violet, pink, blue) +
    cluster(490, 233, -1.15, 0.47, pink, light, violet) +
    cluster(743, 220, 0.81, 0.32, pink, light, violet) +
    cluster(644, 258, -0.58, 0.16, light, '#fff8c8', pink) +
    shape(
      'M382 207L497 212L519 217L459 213ZM536 239L621 246L603 246ZM576 221L697 219L660 223ZM829 157L978 140L963 145L933 146ZM737 199L817 190L826 192ZM628 242L768 238L702 242Z',
      pink,
      0.7,
    ) +
    shape(
      'M367 258L518 267L420 264ZM513 255L653 259L632 260ZM677 217L788 212L764 215ZM939 180L1060 168L1046 172L980 178ZM197 247L355 254L315 254Z',
      light,
      0.88,
    )
  )
}
function comet() {
  return `<g class="comet">
    ${shape('M736 143Q946 59 1134-36Q917 78 742 145Z', 'url(#trail)', 0.45)}
    ${shape('M736 143Q961 48 1121-29Q928 72 736 143Z', 'url(#trail)')}
    ${shape('M736 143Q887 95 1130-27Q909 91 736 143Z', 'url(#trailRose)')}
    ${line('M751 137Q872 92 1100-18', 'url(#trail)', 1.4)}
    ${line('M775 118L1042 4', 'url(#trail)', 0.8, 0.85)}
    ${line('M819 123L1128-16', 'url(#trailRose)', 1.1, 0.78)}
    <circle cx="736" cy="143" r="45" fill="url(#star)"/>
    <path d="M736 117Q737 141 760 143Q737 144 736 169Q735 144 712 143Q735 141 736 117Z" fill="#fffbe3"/>
    <path d="M666 170L756 135" stroke="white" stroke-width=".9" opacity=".72"/>
    <g class="glint"><circle cx="736" cy="143" r="8" fill="#fffef4"/></g>
  </g>`
}
function hills(rand, night) {
  const shadow = night ? '#323274' : '#655194'
  const amber = night ? '#e281a0' : '#ffbf99'
  const distant = night ? '#433979' : '#a06a99'
  const snow = night ? '#a8aff2' : '#ffe4d7'
  return `
    <ellipse cx="636" cy="299" rx="32" ry="30" fill="#ffefc2" opacity=".95"/>
    ${shape('M0 300V219L90 230L165 242L204 240L256 253L271 252L330 261L371 273L392 271L416 280L466 273L520 282L566 285L605 295L633 298L645 301L679 290L704 291L743 277L767 276L792 268L860 275L1200 224V308Z', distant, 0.79)}
    ${shape('M603 300L669 285L725 267L772 252L821 231L845 216L861 205L875 201L889 186L899 181L904 175L917 176L926 183L934 186L939 193L960 207L976 222L987 226L1019 240L1052 254L1133 280L1200 290V310H603Z', 'url(#ridge)')}
    ${shape('M904 175l13 1 9 7 8 3 5 7 21 14 16 15 11 4 64 27 79 27L985 264L867 245L894 209L889 201Z', shadow, 0.86)}
    ${shape('M786 248L845 216L861 205L875 201L889 186L899 181L904 175L917 176L897 191L894 201L873 210L853 226L820 239L842 226Z', amber)}
    ${shape('M854 212L874 201L889 186L899 181L904 175L917 176L925 183L934 186L939 193L960 207L969 217L945 205L929 200L924 197L924 205L913 195L911 204L905 193L900 201L895 202L876 220L889 201L866 215L875 204Z', snow)}
    ${shape('M914 177L918 177L930 186L922 185L941 200L928 194L915 186L914 193L909 191L912 182L900 190Z', shadow, 0.65)}
    ${shape('M878 217L822 254L862 235L894 212L869 241L914 208L908 210L910 202L886 224L896 209ZM740 272L802 249L824 245L768 268Z', amber, 0.73)}
    ${shape('M660 282L809 267L864 269L910 266L874 272L705 280ZM949 233L1093 220L1064 227L974 234ZM802 242L857 237L835 242Z', amber, 0.89)}
    ${shape('M1200 208L1173 217L1155 215L1135 225L1106 231L1085 244L1064 244L1041 257L1004 254L960 262L946 261L899 269L864 274L826 271L786 281L757 280L704 292L664 301H1200Z', shadow)}
    ${shape('M0 197L137 207L165 218L198 223L237 237L261 238L289 248L307 249L382 268L421 276L436 273L506 294L562 301H0Z', shadow, 0.81)}
    ${flecks(
      52,
      [
        ['#ffe3a0', 0.56],
        ['#ffc087', 0.7],
      ],
      () => [rand(195, 1100), rand(293, 300), round(rand(2, 52)), 1],
    )}`
}

function coast(rand, night) {
  let lights = '',
    houses = '',
    water = ''
  const ink = night ? '#101c46' : '#202c61'
  for (let x = 1; x < 1200; x += round(rand(4, 12))) {
    const gap = Math.abs(x - 623)
    if (gap < 90) continue
    const y = round(
      303 - (gap - 85) * 0.089 + 6 * Math.sin(x * 0.034) + 3 * Math.sin(x * 0.067) - rand(0, 11),
    )
    const w = round(rand(4, 16)),
      h = 308 - y
    houses += `M${x} ${y}h${w}v${h}h-${w}z`
    if (rand() > 0.68) houses += `M${x + 1} ${y}l${round(w / 2)}-5l${round(w / 2)} 5Z`
    lights += `M${x + 3} ${round(rand(y + 2, 298))}h${rand() < 0.5 ? 2 : 4}v2h-3Z`
  }
  for (let i = 0; i < 66; i++) {
    const y = rand(298, 418),
      w = rand(3, 18) + (y - 296) * 0.27,
      x = rand(-w, w)
    water += `M${round(629 + x - w * 0.7)} ${round(y)}h${round(w * 1.7)}l-5 1h-${round(w * 1.3)}Z`
  }
  return `${shape(houses, ink)}${shape(lights, '#ffc581', 0.87)}
    ${rect(0, 301, 1200, 125, 'url(#sea)')}
    <ellipse cx="630" cy="307" rx="220" ry="93" fill="url(#warm)"/>
    ${flecks(
      148,
      [
        ['#ffd4ca', 0.42],
        ['#4f5191', 0.43],
        ['#ffd5a0', 0.55],
      ],
      () => [rand(0, 1200), rand(301, 400), round(rand(3, 64)), rand() > 0.9 ? 2 : 1],
    )}
    <g class="ripple">${shape(water, '#fff3bb', 0.88)}</g>
    ${shape('M0 228L140 248L188 262L269 265L298 277L416 298L443 300L482 304L396 308L339 309L310 318L195 331L0 352Z', ink)}
    ${shape('M1200 226L1131 235L1093 257L1042 267L964 272L932 287L886 289L852 298L773 303L821 305L868 309L944 309L954 314L1200 338Z', ink)}
    ${flecks(
      75,
      [
        ['#fff1b7', 1],
        ['#ffae75', 1],
      ],
      (i) => [i % 2 ? rand(84, 322) : rand(970, 1200), rand(276, 301), round(rand(1, 5)), 2],
    )}`
}

function railway(rand) {
  const ink = '#101a39',
    steel = '#333a66'
  let bridge = '',
    train = '',
    cables = ''
  for (let b = 0; b < 1200; b += 104) {
    bridge += shape(`M${b} 375h104v8h-25l-36 29v15H${b + 29}V412L${b} 388Z`, ink)
    bridge += line(`M${b} 380l38 25 39-25m-39 25v15`, steel, 2)
    bridge += line(`M${b + 44} 398l27-17m-27 10 11-9`, steel, 1.2)
  }
  for (let b = 0; b < 1200; b += 15) bridge += `<path d="M${b} 363v10" stroke="${ink}" stroke-width="2"/>`
  for (let i = 0; i < 4; i++) {
    const x = 0 + i * 145
    const windows = Array.from({ length: 12 }, (_, j) => {
      const left = 4 + j * 11.35
      const door = j === 2 || j === 9
      return (
        (door ? rect(left - 1, 3, 11, 25, '#242548') : '') +
        rect(left, 6, 8.9, door ? 13 : 10, i === 1 && j === 10 ? '#8295c8' : 'url(#glass)', 1.2) +
        (rand() < 0.45 ? shape(`M${left + 2} 16v-3q1-4 3 0l2 3Z`, '#814457') : '')
      )
    }).join('')
    train += `<g transform="translate(${x} 0)">
      ${rect(0, 1, 143, 29, '#482953', 3)}
      ${rect(0, 4, 143, 14, '#372e50', 1)}
      ${rect(0, 18, 143, 1, '#ffae81')}
      ${rect(0, 20, 143, 4, '#e56756')}
      ${rect(0, 1, 143, 2, '#ffb885')}
      ${rect(16, -2, 32, 3, ink, 1)}${rect(99, -2, 28, 3, ink, 1)}
      ${rect(0, 29, 143, 4, ink)}
      ${rect(10, 32, 18, 3, ink)}${rect(111, 32, 18, 3, ink)}
      ${windows}
    </g>`
  }
  for (const x of [48, 318, 588, 858, 1128]) {
    cables += line(`M${x} 269q135 22 270 0M${x} 291q135 18 270 0`, ink, 1.3)
    cables += shape(`M${x} 367v-107h4l2 107Zm-5-98h42v3h-42Zm1 21h30v2h-30Zm0 24h43v3h-43Z`, ink)
    cables += line(`M${x + 1} 326l30-10m-29-30 25-15m5 0v5m-13 38v5`, ink, 2)
  }
  const rails = `
    ${bridge}
    ${rect(0, 370, 1200, 11, ink)}
    ${rect(0, 373, 1200, 1, '#b25868')}
    ${line('M0 364H1200', ink, 1.8)}
    ${line('M0 319H1200', ink, 1)}`
  const carriage = `<g transform="translate(669 335)">
      ${train}
      ${shape('M3 1H-6Q-10 1-11 6L-15 19V29L-9 32H3Z', '#e28361')}
      ${shape('M1 4h-9l-4 12h13Z', ink)}${rect(-15, 21, 17, 8, ink)}
      <ellipse cx="-14" cy="23" rx="63" ry="11" fill="url(#warm)"/>
      ${line('M-68 23h54', 'url(#trail)', 0.8, 0.65)}
      ${rect(-16, 21, 7, 3, '#fffbd7', 1)}
      ${line('M75 -2L58 -10L80 -16h-8M367 -2l-17-8 22-6h-8', ink, 2)}
      ${shape('M576 1h5q5 0 7 5l6 13v10l-7 3h-11Z', '#bd5953')}
      ${shape('M578 4h7l6 12h-13Z', ink)}
      <ellipse cx="594" cy="23" rx="14" ry="8" fill="url(#warm)"/>
      ${rect(588, 21, 6, 3, '#ff7a57', 1)}
    </g>`
  return { rails, carriage, cables }
}
function foreground(rand) {
  let trees = '',
    pines = ''
  const dark = '#091229'
  for (let x = -10; x < 412; x += round(rand(5, 10))) {
    const y = round(281 + 0.32 * x + 10 * Math.sin(x * 0.055))
    const h = round(rand(20, 75) * (1 - x / 465))
    trees += `M${x} ${y - h}l${round(h * 0.2)} ${h + 10}v145h-${round(h * 0.4)}v-145Z`
    for (let i = 1; i < 8; i++) {
      const w = round((h * i) / 23)
      pines += `M${x} ${round(y - h + (h * i) / 9)}l${w} ${round(h * 0.23)}l-${w} -3l-${w} 4Z`
    }
  }
  return `${shape(trees + pines, dark)}
    ${shape('M0 246Q101 315 123 327T280 361L339 395L420 407L475 420H0ZM857 420L931 407L1026 410L1066 387L1097 385L1156 366L1200 346V420Z', dark)}
    ${line('M-3 80L46 171Q81 233 319 270M-3 95L46 180Q113 249 319 291', dark, 1.75)}
    ${line('M-2 148L48 204Q152 268 318 313', dark, 1.35)}
    ${shape('M43 322L46 157H52L55 334ZM27 170H81V174H27ZM26 183H73V188H26ZM27 204H90V207H27Z', dark)}
    ${line('M51 205L78 173M30 169v-5m41 5v-5m-38 18v-4m32 4v-4M1042 420l106-49m-63 49 62-40', dark, 3)}
    ${flecks(
      37,
      [
        ['#fba880', 0.85],
        ['#ffdd87', 0.72],
      ],
      () => [rand(0, 251), rand(321, 409), rand() > 0.5 ? 2 : 3, 2],
    )}`
}

// Outlined lettering keeps the wordmark consistent on GitHub and on phones.
const letters = {
  S: [
    54,
    'M51 10C44 2 35 0 25 0C10 0 1 9 1 21C1 33 9 38 22 41C34 44 37 46 37 50C37 55 33 57 26 57C18 57 12 54 6 48L0 60Q9 71 26 71C43 71 53 63 53 49C53 37 45 32 31 28C21 25 17 24 17 20C17 16 20 14 26 14Q36 14 44 22Z',
  ],
  T: [56, 'M0 1H56V16H36V70H20V16H0Z'],
  A: [68, 'M0 70L26 1H43L69 70H52L47 56H21L16 70ZM26 42H42L34 19Z'],
  R: [
    59,
    'M2 70V1H31C47 1 56 10 56 24C56 34 51 41 42 45L59 70H40L26 48H18V70ZM18 15V34H30C36 34 40 30 40 24C40 18 36 15 30 15Z',
  ],
  D: [64, 'M2 1H27C49 1 63 15 63 35C63 56 49 70 27 70H2ZM18 16V55H27C39 55 46 48 46 35C46 24 39 16 27 16Z'],
  U: [61, 'M1 1H17V42C17 51 21 56 30 56C39 56 43 51 43 42V1H59V43C59 61 48 71 30 71C12 71 1 61 1 43Z'],
}
function mark() {
  let x = 0
  return [...'STARDUST']
    .map((letter) => {
      const [width, d] = letters[letter]
      const path = `<path d="${d}" transform="translate(${x})"/>`
      x += width + 7
      return path
    })
    .join('')
}
// The profile is self-contained. Separate layers on the website allow a global pause.
function scene(night, animate) {
  const rand = randomSource(64)
  const back = [sky(rand, night, animate), clouds(night), hills(rand, night), coast(rand, night)]
  const { rails, carriage, cables } = railway(rand)
  return { back: back.join('\n') + rails, carriage, front: cables + foreground(rand) }
}
function banner(night, compact) {
  const [x, w] = compact ? [342, 810] : [0, 1200]
  const title = compact ? 'translate(395 5) scale(.91)' : 'translate(83 44) scale(1.095)'
  const { back, carriage, front } = scene(night, true)
  return `<svg xmlns="http://www.w3.org/2000/svg" width="${w}" height="494" viewBox="${x} -74 ${w} 494" role="img" aria-label="STARDUST">
  <clipPath id="crop">${rect(x, -74, w, 494, 'white', 23)}</clipPath>
  ${atmosphere(night, true)}
  <g clip-path="url(#crop)">
    ${rect(0, -74, 1200, 78, night ? '#040b26' : '#0e1751')}
    ${back}
    ${upperStars()}
    ${comet()}
    <g class="train">${carriage}</g>
    ${front}
    <g transform="${title}" fill="#fffcf2" fill-rule="evenodd">
      ${mark()}
      <text x="3" y="107" font-size="16" font-family="Arial,Helvetica,sans-serif" font-weight="600" letter-spacing="4.7">DEEPSEEK HARNESS</text>
      <use href="#spark" x="285" y="101"/>
      <text x="310" y="107" font-size="16" font-family="Arial,Helvetica,sans-serif" font-weight="600" letter-spacing="4.6">PLUGINS</text>
    </g>
  </g>
</svg>\n`
}

// The website uses the same horizon with extra sky for narrow and tall viewports.
function upperStars() {
  const rand = randomSource(321)
  return flecks(
    430,
    [
      ['#bcdeff', 0.65],
      ['white', 0.42],
      ['#99baed', 0.52],
    ],
    () => {
      const s = rand() > 0.9 ? 2 : 1
      return [rand(0, 1200), rand(-420, -2), s, s]
    },
  )
}

function website(target) {
  const { back, carriage, front } = scene(false, false)
  const layer = (name, view, content) => {
    const [, , width, height] = view.split(' ')
    const svg = `<svg xmlns="http://www.w3.org/2000/svg" width="${width}" height="${height}" viewBox="${view}" preserveAspectRatio="none">
    ${content}
  </svg>\n`
    fs.writeFileSync(target + '/' + name + '.svg', svg.replace(/ +$/gm, ''))
  }
  const space = gradient('space', [
    [0, '#040b21'],
    [100, '#0e1751'],
  ])
  const defs = atmosphere(false)
  layer(
    'shore',
    '0 -420 1200 840',
    defs + '<defs>' + space + '</defs>' + rect(0, -420, 1200, 421, 'url(#space)') + upperStars() + back,
  )
  layer('train', '570 315 720 60', defs + carriage)
  layer('pines', '0 70 1200 350', front)
  layer('comet', '648 -48 504 252', defs + comet())
  const rand = randomSource(38)
  const reflections = flecks(
    84,
    [
      ['#fff6bd', 0.98],
      ['#ffe7a3', 0.6],
    ],
    () => {
      const y = rand(0, 55)
      return [rand(618 - y, 642 + y), 302 + y, round(rand(3, 24)), rand() < 0.83 ? 1 : 2]
    },
  )
  layer('tide', '510 300 240 60', reflections)
}

for (const dark of [false, true]) {
  const theme = dark ? 'dark' : 'light'
  write('hero-' + theme, banner(dark, false))
  write('compact-' + theme, banner(dark, true))
}
// The website ships standalone copies of the artwork. Rebuild from the same source.
if (process.argv[2] === '--website') {
  const target = process.argv[3]
  website(target)
  fs.writeFileSync(
    target + '/letters.svg',
    '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 521 71" fill="#fffdf5" fill-rule="evenodd">' +
      mark() +
      '</svg>\n',
  )
}
